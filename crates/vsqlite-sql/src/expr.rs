//! Typed SQL expression evaluator implementing SQLite3 3-valued logic (`NULL`),
//! arithmetic, comparisons, `IN`, `BETWEEN`, `||`, `LIKE`, `CASE`, `CAST`, and
//! built-in scalar functions.

use crate::ast::{BinaryOp, UnaryOp};
use crate::binder::{BoundExpr, ColumnTarget};
use crate::value::{
    compare_value, sql_eq, sql_ge, sql_gt, sql_is, sql_is_not, sql_le, sql_lt, sql_ne, Affinity,
    TriBool, Value,
};
use crate::SqlError;

/// Evaluation context for a single row and bound positional parameters.
#[derive(Debug, Clone, Copy)]
pub struct RowContext<'a> {
    pub rowid: Option<i64>,
    pub table_rowids: &'a [Option<i64>],
    pub values: &'a [Value],
    pub params: &'a [Value],
}

impl<'a> RowContext<'a> {
    /// Context with no table row (for constant expressions, `VALUES`, `LIMIT`, `SELECT 1+2`).
    pub const fn empty(params: &'a [Value]) -> Self {
        Self {
            rowid: None,
            table_rowids: &[],
            values: &[],
            params,
        }
    }

    /// Context for a single-table row.
    pub const fn single(rowid: Option<i64>, values: &'a [Value], params: &'a [Value]) -> Self {
        Self {
            rowid,
            table_rowids: &[],
            values,
            params,
        }
    }
}

/// Evaluates a [`BoundExpr`] against a [`RowContext`].
pub fn eval_expr(expr: &BoundExpr, ctx: &RowContext<'_>) -> Result<Value, SqlError> {
    match expr {
        BoundExpr::Literal(v) => Ok(v.clone()),
        BoundExpr::Column(target) => match target {
            ColumnTarget::Slot(idx) => Ok(ctx.values.get(*idx).cloned().unwrap_or(Value::Null)),
            ColumnTarget::Rowid => Ok(ctx.rowid.map(Value::Integer).unwrap_or(Value::Null)),
            ColumnTarget::TableRowid(idx) => Ok(ctx
                .table_rowids
                .get(*idx)
                .copied()
                .flatten()
                .or(if *idx == 0 { ctx.rowid } else { None })
                .map(Value::Integer)
                .unwrap_or(Value::Null)),
        },
        BoundExpr::Param(idx) => Ok(ctx.params.get(*idx).cloned().unwrap_or(Value::Null)),
        BoundExpr::UnaryOp { op, expr } => {
            let v = eval_expr(expr, ctx)?;
            eval_unary(*op, v)
        }
        BoundExpr::BinaryOp { left, op, right } => eval_binary(left, *op, right, ctx),
        BoundExpr::IsNull { expr, negated } => {
            let v = eval_expr(expr, ctx)?;
            let res = if *negated { !v.is_null() } else { v.is_null() };
            Ok(Value::Integer(if res { 1 } else { 0 }))
        }
        BoundExpr::Between {
            expr,
            low,
            high,
            negated,
        } => {
            let v = eval_expr(expr, ctx)?;
            let lo = eval_expr(low, ctx)?;
            let hi = eval_expr(high, ctx)?;
            let tb = sql_ge(&v, &lo).and(sql_le(&v, &hi));
            let final_tb = if *negated { tb.not() } else { tb };
            Ok(final_tb.to_value())
        }
        BoundExpr::InList {
            expr,
            list,
            negated,
        } => {
            if list.is_empty() {
                return Ok(Value::Integer(if *negated { 1 } else { 0 }));
            }
            let lhs = eval_expr(expr, ctx)?;
            if lhs.is_null() {
                return Ok(Value::Null);
            }
            let mut saw_null = false;
            for item in list {
                let rhs = eval_expr(item, ctx)?;
                match sql_eq(&lhs, &rhs) {
                    TriBool::True => {
                        return Ok(Value::Integer(if *negated { 0 } else { 1 }));
                    }
                    TriBool::Unknown => saw_null = true,
                    TriBool::False => {}
                }
            }
            if saw_null {
                Ok(Value::Null)
            } else {
                Ok(Value::Integer(if *negated { 1 } else { 0 }))
            }
        }
        BoundExpr::InSubquery { .. }
        | BoundExpr::ScalarSubquery(_)
        | BoundExpr::Exists { .. } => Err(SqlError::Exec(
            "unresolved subquery expression reached eval_expr".into(),
        )),
        BoundExpr::Like {
            expr,
            pattern,
            escape,
            negated,
        } => {
            let val = eval_expr(expr, ctx)?;
            let pat = eval_expr(pattern, ctx)?;
            let esc = match escape {
                Some(e) => {
                    let ev = eval_expr(e, ctx)?;
                    if ev.is_null() {
                        return Ok(Value::Null);
                    }
                    let s = value_to_string(&ev);
                    let mut chars = s.chars();
                    let ch = chars.next().ok_or_else(|| {
                        SqlError::Exec("ESCAPE expression must be a single character".into())
                    })?;
                    if chars.next().is_some() {
                        return Err(SqlError::Exec(
                            "ESCAPE expression must be a single character".into(),
                        ));
                    }
                    Some(ch)
                }
                None => None,
            };
            if val.is_null() || pat.is_null() {
                return Ok(Value::Null);
            }
            let text_s = value_to_string(&val);
            let pat_s = value_to_string(&pat);
            let matched = sqlite_like(&text_s, &pat_s, esc);
            let out = if *negated { !matched } else { matched };
            Ok(Value::Integer(if out { 1 } else { 0 }))
        }
        BoundExpr::Glob {
            expr,
            pattern,
            negated,
        } => {
            let val = eval_expr(expr, ctx)?;
            let pat = eval_expr(pattern, ctx)?;
            if val.is_null() || pat.is_null() {
                return Ok(Value::Null);
            }
            let text_s = value_to_string(&val);
            let pat_s = value_to_string(&pat);
            let matched = sqlite_glob(&text_s, &pat_s);
            let out = if *negated { !matched } else { matched };
            Ok(Value::Integer(if out { 1 } else { 0 }))
        }
        BoundExpr::Case {
            operand,
            when_clauses,
            else_clause,
        } => {
            let op_val = match operand {
                Some(op) => Some(eval_expr(op, ctx)?),
                None => None,
            };
            for (when_expr, then_expr) in when_clauses {
                let wv = eval_expr(when_expr, ctx)?;
                let matched = match &op_val {
                    Some(ov) => sql_eq(ov, &wv).is_true(),
                    None => TriBool::from_value(&wv).is_true(),
                };
                if matched {
                    return eval_expr(then_expr, ctx);
                }
            }
            match else_clause {
                Some(el) => eval_expr(el, ctx),
                None => Ok(Value::Null),
            }
        }
        BoundExpr::Cast { expr, affinity, .. } => {
            let v = eval_expr(expr, ctx)?;
            Ok(eval_cast(v, *affinity))
        }
        BoundExpr::AffinityCoerce { expr, affinity } => {
            let v = eval_expr(expr, ctx)?;
            Ok(affinity.apply(v))
        }
        BoundExpr::FunctionCall {
            name,
            args,
            is_wildcard,
            ..
        } => eval_function(name, args, *is_wildcard, ctx),
    }
}

fn eval_unary(op: UnaryOp, v: Value) -> Result<Value, SqlError> {
    if v.is_null() {
        return Ok(Value::Null);
    }
    match op {
        UnaryOp::Plus => Ok(v),
        UnaryOp::Minus => match to_number(&v) {
            Num::Int(i) => match i.checked_neg() {
                Some(n) => Ok(Value::Integer(n)),
                None => Ok(Value::from_f64(-(i as f64))),
            },
            Num::Real(r) => Ok(Value::from_f64(-r)),
        },
        UnaryOp::Not => Ok(TriBool::from_value(&v).not().to_value()),
        UnaryOp::BitNot => Ok(Value::Integer(!to_i64(&v))),
    }
}

fn eval_binary(
    left: &BoundExpr,
    op: BinaryOp,
    right: &BoundExpr,
    ctx: &RowContext<'_>,
) -> Result<Value, SqlError> {
    // Logical AND / OR with Kleene 3VL
    if matches!(op, BinaryOp::And | BinaryOp::Or) {
        let lv = eval_expr(left, ctx)?;
        let ltb = TriBool::from_value(&lv);
        let rv = eval_expr(right, ctx)?;
        let rtb = TriBool::from_value(&rv);
        let out = match op {
            BinaryOp::And => ltb.and(rtb),
            BinaryOp::Or => ltb.or(rtb),
            _ => unreachable!(),
        };
        return Ok(out.to_value());
    }

    let lv = eval_expr(left, ctx)?;
    let rv = eval_expr(right, ctx)?;

    match op {
        BinaryOp::Eq => Ok(sql_eq(&lv, &rv).to_value()),
        BinaryOp::Ne => Ok(sql_ne(&lv, &rv).to_value()),
        BinaryOp::Lt => Ok(sql_lt(&lv, &rv).to_value()),
        BinaryOp::Le => Ok(sql_le(&lv, &rv).to_value()),
        BinaryOp::Gt => Ok(sql_gt(&lv, &rv).to_value()),
        BinaryOp::Ge => Ok(sql_ge(&lv, &rv).to_value()),
        BinaryOp::Is => Ok(sql_is(&lv, &rv).to_value()),
        BinaryOp::IsNot => Ok(sql_is_not(&lv, &rv).to_value()),
        BinaryOp::Concat => {
            if lv.is_null() || rv.is_null() {
                Ok(Value::Null)
            } else {
                let mut s = value_to_string(&lv);
                s.push_str(&value_to_string(&rv));
                Ok(Value::Text(s))
            }
        }
        BinaryOp::Add | BinaryOp::Sub | BinaryOp::Mul | BinaryOp::Div | BinaryOp::Mod => {
            if lv.is_null() || rv.is_null() {
                return Ok(Value::Null);
            }
            eval_arith(op, &lv, &rv)
        }
        BinaryOp::BitAnd | BinaryOp::BitOr | BinaryOp::ShiftL | BinaryOp::ShiftR => {
            if lv.is_null() || rv.is_null() {
                return Ok(Value::Null);
            }
            let a = to_i64(&lv);
            let b = to_i64(&rv);
            let res = match op {
                BinaryOp::BitAnd => a & b,
                BinaryOp::BitOr => a | b,
                BinaryOp::ShiftL => {
                    if b <= -64 || b >= 64 {
                        0
                    } else if b >= 0 {
                        a.wrapping_shl(b as u32)
                    } else {
                        a.wrapping_shr((-b) as u32)
                    }
                }
                BinaryOp::ShiftR => {
                    if b >= 64 {
                        if a < 0 { -1 } else { 0 }
                    } else if b <= -64 {
                        0
                    } else if b >= 0 {
                        a.wrapping_shr(b as u32)
                    } else {
                        a.wrapping_shl((-b) as u32)
                    }
                }
                _ => unreachable!(),
            };
            Ok(Value::Integer(res))
        }
        BinaryOp::And | BinaryOp::Or => unreachable!(),
    }
}

#[derive(Debug, Clone, Copy)]
pub(crate) enum Num {
    Int(i64),
    Real(f64),
}

pub(crate) fn to_number(v: &Value) -> Num {
    match v {
        Value::Null => Num::Int(0),
        Value::Integer(i) => Num::Int(*i),
        Value::Real(r) => Num::Real(*r),
        Value::Text(s) => parse_sqlite_number(s),
        Value::Blob(b) => match std::str::from_utf8(b) {
            Ok(s) => parse_sqlite_number(s),
            Err(_) => Num::Int(0),
        },
    }
}

fn parse_sqlite_number(s: &str) -> Num {
    let trimmed = s.trim_start();
    if trimmed.is_empty() {
        return Num::Int(0);
    }
    let bytes = trimmed.as_bytes();
    let mut end = 0usize;
    if end < bytes.len() && (bytes[end] == b'+' || bytes[end] == b'-') {
        end += 1;
    }
    let mut has_digits = false;
    let mut is_float = false;
    while end < bytes.len() && bytes[end].is_ascii_digit() {
        has_digits = true;
        end += 1;
    }
    if end < bytes.len() && bytes[end] == b'.' {
        is_float = true;
        end += 1;
        while end < bytes.len() && bytes[end].is_ascii_digit() {
            has_digits = true;
            end += 1;
        }
    }
    if !has_digits {
        return Num::Int(0);
    }
    if end < bytes.len() && (bytes[end] == b'e' || bytes[end] == b'E') {
        let exp_start = end;
        end += 1;
        if end < bytes.len() && (bytes[end] == b'+' || bytes[end] == b'-') {
            end += 1;
        }
        let mut exp_digits = false;
        while end < bytes.len() && bytes[end].is_ascii_digit() {
            exp_digits = true;
            end += 1;
        }
        if exp_digits {
            is_float = true;
        } else {
            end = exp_start;
        }
    }
    let prefix = &trimmed[..end];
    if !is_float {
        if let Ok(i) = prefix.parse::<i64>() {
            return Num::Int(i);
        }
    }
    match prefix.parse::<f64>() {
        Ok(r) if r.is_finite() => Num::Real(r),
        _ => Num::Int(0),
    }
}

fn to_i64(v: &Value) -> i64 {
    match to_number(v) {
        Num::Int(i) => i,
        Num::Real(r) => r as i64,
    }
}

fn to_f64(v: &Value) -> f64 {
    match to_number(v) {
        Num::Int(i) => i as f64,
        Num::Real(r) => r,
    }
}

fn eval_arith(op: BinaryOp, lv: &Value, rv: &Value) -> Result<Value, SqlError> {
    match (to_number(lv), to_number(rv)) {
        (Num::Int(a), Num::Int(b)) => match op {
            BinaryOp::Add => Ok(match a.checked_add(b) {
                Some(v) => Value::Integer(v),
                None => Value::from_f64((a as f64) + (b as f64)),
            }),
            BinaryOp::Sub => Ok(match a.checked_sub(b) {
                Some(v) => Value::Integer(v),
                None => Value::from_f64((a as f64) - (b as f64)),
            }),
            BinaryOp::Mul => Ok(match a.checked_mul(b) {
                Some(v) => Value::Integer(v),
                None => Value::from_f64((a as f64) * (b as f64)),
            }),
            BinaryOp::Div => {
                if b == 0 {
                    Ok(Value::Null)
                } else {
                    Ok(match a.checked_div(b) {
                        Some(v) => Value::Integer(v),
                        None => Value::from_f64((a as f64) / (b as f64)),
                    })
                }
            }
            BinaryOp::Mod => {
                if b == 0 {
                    Ok(Value::Null)
                } else if a == i64::MIN && b == -1 {
                    Ok(Value::Integer(0))
                } else {
                    Ok(Value::Integer(a % b))
                }
            }
            _ => unreachable!(),
        },
        (na, nb) => {
            let a = match na {
                Num::Int(i) => i as f64,
                Num::Real(r) => r,
            };
            let b = match nb {
                Num::Int(i) => i as f64,
                Num::Real(r) => r,
            };
            match op {
                BinaryOp::Add => Ok(Value::from_f64(a + b)),
                BinaryOp::Sub => Ok(Value::from_f64(a - b)),
                BinaryOp::Mul => Ok(Value::from_f64(a * b)),
                BinaryOp::Div => {
                    if b == 0.0 {
                        Ok(Value::Null)
                    } else {
                        Ok(Value::from_f64(a / b))
                    }
                }
                BinaryOp::Mod => {
                    let ai = a as i64;
                    let bi = b as i64;
                    if bi == 0 {
                        Ok(Value::Null)
                    } else if ai == i64::MIN && bi == -1 {
                        Ok(Value::Integer(0))
                    } else {
                        Ok(Value::Integer(ai % bi))
                    }
                }
                _ => unreachable!(),
            }
        }
    }
}

fn eval_cast(v: Value, affinity: Affinity) -> Value {
    if v.is_null() {
        return Value::Null;
    }
    match affinity {
        Affinity::Integer => Value::Integer(to_i64(&v)),
        Affinity::Real => Value::from_f64(to_f64(&v)),
        Affinity::Text => Value::Text(value_to_string(&v)),
        Affinity::Blob => match v {
            Value::Blob(b) => Value::Blob(b),
            other => Value::Blob(value_to_string(&other).into_bytes()),
        },
        Affinity::Numeric => match to_number(&v) {
            Num::Int(i) => Value::Integer(i),
            Num::Real(r) => Affinity::Numeric.apply(Value::from_f64(r)),
        },
    }
}

pub(crate) fn value_to_string(v: &Value) -> String {
    match v {
        Value::Null => String::new(),
        Value::Integer(i) => i.to_string(),
        Value::Real(r) => format_sqlite_real(*r),
        Value::Text(s) => s.clone(),
        Value::Blob(b) => String::from_utf8_lossy(b).into_owned(),
    }
}

fn format_sqlite_real(r: f64) -> String {
    if r.fract() == 0.0 && r.is_finite() && r.abs() < 1e15 {
        format!("{r:.1}")
    } else {
        format!("{r}")
    }
}

/// Iterative SQLite `LIKE` matcher (ASCII case-insensitive, `%` = 0+ chars, `_` = 1 char).
pub fn sqlite_like(text: &str, pattern: &str, escape: Option<char>) -> bool {
    let t: Vec<char> = text.chars().collect();
    let p: Vec<char> = pattern.chars().collect();

    // Parse pattern into tokens: WildcardAny (%), WildcardOne (_), Literal(char)
    #[derive(Clone, Copy)]
    enum PatTok {
        Any,
        One,
        Lit(char),
    }
    let mut toks = Vec::with_capacity(p.len());
    let mut i = 0usize;
    while i < p.len() {
        let ch = p[i];
        if Some(ch) == escape {
            if i + 1 < p.len() {
                toks.push(PatTok::Lit(p[i + 1]));
                i += 2;
            } else {
                toks.push(PatTok::Lit(ch));
                i += 1;
            }
        } else if ch == '%' {
            if !matches!(toks.last(), Some(PatTok::Any)) {
                toks.push(PatTok::Any);
            }
            i += 1;
        } else if ch == '_' {
            toks.push(PatTok::One);
            i += 1;
        } else {
            toks.push(PatTok::Lit(ch));
            i += 1;
        }
    }

    // Two-pointer greedy backtracking (O(N*M) worst-case, zero recursion).
    let mut ti = 0usize;
    let mut pi = 0usize;
    let mut star_pi: Option<usize> = None;
    let mut star_ti: usize = 0;

    while ti < t.len() {
        if pi < toks.len() {
            match toks[pi] {
                PatTok::Any => {
                    star_pi = Some(pi);
                    star_ti = ti;
                    pi += 1;
                    continue;
                }
                PatTok::One => {
                    ti += 1;
                    pi += 1;
                    continue;
                }
                PatTok::Lit(c) if ascii_ci_eq(t[ti], c) => {
                    ti += 1;
                    pi += 1;
                    continue;
                }
                _ => {}
            }
        }
        if let Some(sp) = star_pi {
            star_ti += 1;
            ti = star_ti;
            pi = sp + 1;
        } else {
            return false;
        }
    }

    while pi < toks.len() && matches!(toks[pi], PatTok::Any) {
        pi += 1;
    }
    pi == toks.len()
}

fn ascii_ci_eq(a: char, b: char) -> bool {
    if a.is_ascii() && b.is_ascii() {
        a.eq_ignore_ascii_case(&b)
    } else {
        a == b
    }
}

/// Iterative SQLite `GLOB` matcher (case-sensitive, `*` = 0+ chars, `?` = 1 char,
/// `[...]` / `[^...]` character classes with ranges `a-z`).
pub fn sqlite_glob(text: &str, pattern: &str) -> bool {
    let t: Vec<char> = text.chars().collect();
    let p: Vec<char> = pattern.chars().collect();

    #[derive(Clone)]
    enum GlobTok {
        Star,
        AnyOne,
        Lit(char),
        Class { negated: bool, items: Vec<(char, char)> },
    }

    let mut toks = Vec::with_capacity(p.len());
    let mut i = 0usize;
    while i < p.len() {
        match p[i] {
            '*' => {
                if !matches!(toks.last(), Some(GlobTok::Star)) {
                    toks.push(GlobTok::Star);
                }
                i += 1;
            }
            '?' => {
                toks.push(GlobTok::AnyOne);
                i += 1;
            }
            '[' => {
                let mut j = i + 1;
                let negated = if j < p.len() && p[j] == '^' {
                    j += 1;
                    true
                } else {
                    false
                };
                let mut items = Vec::new();
                let mut closed = false;
                let start_j = j;
                while j < p.len() {
                    if p[j] == ']' && j > start_j {
                        closed = true;
                        j += 1;
                        break;
                    }
                    let lo = p[j];
                    if j + 2 < p.len() && p[j + 1] == '-' && p[j + 2] != ']' {
                        let hi = p[j + 2];
                        items.push((lo, hi));
                        j += 3;
                    } else {
                        items.push((lo, lo));
                        j += 1;
                    }
                }
                if closed {
                    toks.push(GlobTok::Class { negated, items });
                    i = j;
                } else {
                    // Unclosed `[` never matches in SQLite GLOB.
                    return false;
                }
            }
            c => {
                toks.push(GlobTok::Lit(c));
                i += 1;
            }
        }
    }

    let mut ti = 0usize;
    let mut pi = 0usize;
    let mut star_pi: Option<usize> = None;
    let mut star_ti: usize = 0;

    while ti < t.len() {
        if pi < toks.len() {
            match &toks[pi] {
                GlobTok::Star => {
                    star_pi = Some(pi);
                    star_ti = ti;
                    pi += 1;
                    continue;
                }
                GlobTok::AnyOne => {
                    ti += 1;
                    pi += 1;
                    continue;
                }
                GlobTok::Lit(c) if t[ti] == *c => {
                    ti += 1;
                    pi += 1;
                    continue;
                }
                GlobTok::Class { negated, items } => {
                    let ch = t[ti];
                    let in_set = items.iter().any(|&(lo, hi)| ch >= lo && ch <= hi);
                    let ok = if *negated { !in_set } else { in_set };
                    if ok {
                        ti += 1;
                        pi += 1;
                        continue;
                    }
                }
                _ => {}
            }
        }
        if let Some(sp) = star_pi {
            star_ti += 1;
            ti = star_ti;
            pi = sp + 1;
        } else {
            return false;
        }
    }

    while pi < toks.len() && matches!(toks[pi], GlobTok::Star) {
        pi += 1;
    }
    pi == toks.len()
}

fn eval_function(
    name: &str,
    args: &[BoundExpr],
    is_wildcard: bool,
    ctx: &RowContext<'_>,
) -> Result<Value, SqlError> {
    if is_wildcard {
        return Err(SqlError::Exec(format!(
            "aggregate function '{name}(*)' is not yet supported in MVP executor"
        )));
    }
    match name {
        "COALESCE" => {
            if args.len() < 2 {
                return Err(SqlError::Bind(
                    "COALESCE() requires at least 2 arguments".into(),
                ));
            }
            for arg in args {
                let v = eval_expr(arg, ctx)?;
                if !v.is_null() {
                    return Ok(v);
                }
            }
            Ok(Value::Null)
        }
        "IFNULL" => {
            if args.len() != 2 {
                return Err(SqlError::Bind(
                    "IFNULL() requires exactly 2 arguments".into(),
                ));
            }
            let a = eval_expr(&args[0], ctx)?;
            if !a.is_null() {
                Ok(a)
            } else {
                eval_expr(&args[1], ctx)
            }
        }
        "NULLIF" => {
            if args.len() != 2 {
                return Err(SqlError::Bind(
                    "NULLIF() requires exactly 2 arguments".into(),
                ));
            }
            let a = eval_expr(&args[0], ctx)?;
            let b = eval_expr(&args[1], ctx)?;
            if sql_eq(&a, &b).is_true() {
                Ok(Value::Null)
            } else {
                Ok(a)
            }
        }
        "LENGTH" => {
            if args.len() != 1 {
                return Err(SqlError::Bind(
                    "LENGTH() requires exactly 1 argument".into(),
                ));
            }
            let v = eval_expr(&args[0], ctx)?;
            match v {
                Value::Null => Ok(Value::Null),
                Value::Text(s) => Ok(Value::Integer(s.chars().count() as i64)),
                Value::Blob(b) => Ok(Value::Integer(b.len() as i64)),
                Value::Integer(i) => Ok(Value::Integer(i.to_string().len() as i64)),
                Value::Real(r) => Ok(Value::Integer(format_sqlite_real(r).len() as i64)),
            }
        }
        "ABS" => {
            if args.len() != 1 {
                return Err(SqlError::Bind("ABS() requires exactly 1 argument".into()));
            }
            let v = eval_expr(&args[0], ctx)?;
            if v.is_null() {
                return Ok(Value::Null);
            }
            match to_number(&v) {
                Num::Int(i) => i
                    .checked_abs()
                    .map(Value::Integer)
                    .ok_or_else(|| SqlError::Exec("integer overflow in ABS()".into())),
                Num::Real(r) => Ok(Value::from_f64(r.abs())),
            }
        }
        "LOWER" => {
            if args.len() != 1 {
                return Err(SqlError::Bind("LOWER() requires exactly 1 argument".into()));
            }
            let v = eval_expr(&args[0], ctx)?;
            if v.is_null() {
                Ok(Value::Null)
            } else {
                Ok(Value::Text(value_to_string(&v).to_ascii_lowercase()))
            }
        }
        "UPPER" => {
            if args.len() != 1 {
                return Err(SqlError::Bind("UPPER() requires exactly 1 argument".into()));
            }
            let v = eval_expr(&args[0], ctx)?;
            if v.is_null() {
                Ok(Value::Null)
            } else {
                Ok(Value::Text(value_to_string(&v).to_ascii_uppercase()))
            }
        }
        "TYPEOF" => {
            if args.len() != 1 {
                return Err(SqlError::Bind(
                    "TYPEOF() requires exactly 1 argument".into(),
                ));
            }
            let v = eval_expr(&args[0], ctx)?;
            let ty = match v {
                Value::Null => "null",
                Value::Integer(_) => "integer",
                Value::Real(r) if r.is_nan() => "null",
                Value::Real(_) => "real",
                Value::Text(_) => "text",
                Value::Blob(_) => "blob",
            };
            Ok(Value::Text(ty.into()))
        }
        "SUBSTR" | "SUBSTRING" => {
            if args.len() != 2 && args.len() != 3 {
                return Err(SqlError::Bind(
                    "SUBSTR() requires 2 or 3 arguments".into(),
                ));
            }
            let s_val = eval_expr(&args[0], ctx)?;
            let start_val = eval_expr(&args[1], ctx)?;
            let len_val = if args.len() == 3 {
                Some(eval_expr(&args[2], ctx)?)
            } else {
                None
            };
            if s_val.is_null()
                || start_val.is_null()
                || len_val.as_ref().is_some_and(Value::is_null)
            {
                return Ok(Value::Null);
            }
            let s = value_to_string(&s_val);
            let chars: Vec<char> = s.chars().collect();
            let total = chars.len() as i64;
            let mut start = to_i64(&start_val);
            let mut len = len_val.as_ref().map(to_i64).unwrap_or(total);
            if start < 0 {
                start = total.saturating_add(start).saturating_add(1);
            } else if start == 0 {
                start = 1;
                if len > 0 {
                    len -= 1;
                }
            }
            if len < 0 {
                // Negative length in SQLite returns characters preceding `start`
                let start_idx = start.saturating_sub(1);
                let end = start_idx.clamp(0, total) as usize;
                let begin = start_idx.saturating_add(len).clamp(0, total) as usize;
                let out: String = chars[begin..end].iter().collect();
                return Ok(Value::Text(out));
            }
            let start_idx = start.saturating_sub(1);
            let begin = start_idx.clamp(0, total) as usize;
            let end = start_idx.saturating_add(len).clamp(0, total) as usize;
            let out: String = if begin < end {
                chars[begin..end].iter().collect()
            } else {
                String::new()
            };
            Ok(Value::Text(out))
        }
        "TRIM" | "LTRIM" | "RTRIM" => {
            if args.len() != 1 && args.len() != 2 {
                return Err(SqlError::Bind(format!(
                    "{name}() requires 1 or 2 arguments"
                )));
            }
            let s_val = eval_expr(&args[0], ctx)?;
            if s_val.is_null() {
                return Ok(Value::Null);
            }
            let chars_to_trim: Vec<char> = if args.len() == 2 {
                let c_val = eval_expr(&args[1], ctx)?;
                if c_val.is_null() {
                    return Ok(Value::Null);
                }
                value_to_string(&c_val).chars().collect()
            } else {
                vec![' ']
            };
            let s = value_to_string(&s_val);
            let pred = |c: char| chars_to_trim.contains(&c);
            let trimmed = match name {
                "TRIM" => s.trim_matches(pred),
                "LTRIM" => s.trim_start_matches(pred),
                "RTRIM" => s.trim_end_matches(pred),
                _ => unreachable!(),
            };
            Ok(Value::Text(trimmed.to_owned()))
        }
        "REPLACE" => {
            if args.len() != 3 {
                return Err(SqlError::Bind(
                    "REPLACE() requires exactly 3 arguments".into(),
                ));
            }
            let x = eval_expr(&args[0], ctx)?;
            let y = eval_expr(&args[1], ctx)?;
            let z = eval_expr(&args[2], ctx)?;
            if x.is_null() || y.is_null() || z.is_null() {
                return Ok(Value::Null);
            }
            let xs = value_to_string(&x);
            let ys = value_to_string(&y);
            let zs = value_to_string(&z);
            if ys.is_empty() {
                Ok(Value::Text(xs))
            } else {
                Ok(Value::Text(xs.replace(&ys, &zs)))
            }
        }
        "INSTR" => {
            if args.len() != 2 {
                return Err(SqlError::Bind(
                    "INSTR() requires exactly 2 arguments".into(),
                ));
            }
            let x = eval_expr(&args[0], ctx)?;
            let y = eval_expr(&args[1], ctx)?;
            if x.is_null() || y.is_null() {
                return Ok(Value::Null);
            }
            if let (Value::Blob(xb), Value::Blob(yb)) = (&x, &y) {
                if yb.is_empty() {
                    return Ok(Value::Integer(1));
                }
                let pos = xb
                    .windows(yb.len())
                    .position(|w| w == yb.as_slice())
                    .map(|p| (p + 1) as i64)
                    .unwrap_or(0);
                return Ok(Value::Integer(pos));
            }
            let xs = value_to_string(&x);
            let ys = value_to_string(&y);
            if ys.is_empty() {
                return Ok(Value::Integer(1));
            }
            match xs.find(&ys) {
                Some(byte_idx) => {
                    let char_idx = xs[..byte_idx].chars().count() as i64 + 1;
                    Ok(Value::Integer(char_idx))
                }
                None => Ok(Value::Integer(0)),
            }
        }
        "ROUND" => {
            if args.len() != 1 && args.len() != 2 {
                return Err(SqlError::Bind(
                    "ROUND() requires 1 or 2 arguments".into(),
                ));
            }
            let x = eval_expr(&args[0], ctx)?;
            if x.is_null() {
                return Ok(Value::Null);
            }
            let digits = if args.len() == 2 {
                let y = eval_expr(&args[1], ctx)?;
                if y.is_null() {
                    return Ok(Value::Null);
                }
                to_i64(&y).clamp(0, 30) as i32
            } else {
                0
            };
            let val = to_f64(&x);
            let rounded = sqlite_round(val, digits);
            let norm = if rounded == 0.0 { 0.0 } else { rounded };
            Ok(Value::from_f64(norm))
        }
        "HEX" => {
            if args.len() != 1 {
                return Err(SqlError::Bind("HEX() requires exactly 1 argument".into()));
            }
            let v = eval_expr(&args[0], ctx)?;
            let bytes: Vec<u8> = match v {
                Value::Null => return Ok(Value::Text(String::new())),
                Value::Blob(b) => b,
                other => value_to_string(&other).into_bytes(),
            };
            const HEX_CHARS: &[u8; 16] = b"0123456789ABCDEF";
            let mut out = String::with_capacity(bytes.len() * 2);
            for b in bytes {
                out.push(HEX_CHARS[(b >> 4) as usize] as char);
                out.push(HEX_CHARS[(b & 0x0F) as usize] as char);
            }
            Ok(Value::Text(out))
        }
        "ZEROBLOB" => {
            if args.len() != 1 {
                return Err(SqlError::Bind(
                    "ZEROBLOB() requires exactly 1 argument".into(),
                ));
            }
            let v = eval_expr(&args[0], ctx)?;
            if v.is_null() {
                return Ok(Value::Blob(Vec::new()));
            }
            let n = to_i64(&v);
            if n <= 0 {
                return Ok(Value::Blob(Vec::new()));
            }
            let len = usize::try_from(n).unwrap_or(usize::MAX);
            if len > 16 * 1024 * 1024 {
                return Err(SqlError::Exec("string or blob too big".into()));
            }
            Ok(Value::Blob(vec![0u8; len]))
        }
        "LIKE" => {
            if args.len() != 2 && args.len() != 3 {
                return Err(SqlError::Bind(
                    "LIKE() requires 2 or 3 arguments".into(),
                ));
            }
            let pat = eval_expr(&args[0], ctx)?;
            let val = eval_expr(&args[1], ctx)?;
            let esc = if args.len() == 3 {
                let ev = eval_expr(&args[2], ctx)?;
                if ev.is_null() {
                    return Ok(Value::Null);
                }
                let s = value_to_string(&ev);
                let mut chars = s.chars();
                let ch = chars.next().ok_or_else(|| {
                    SqlError::Exec("ESCAPE expression must be a single character".into())
                })?;
                if chars.next().is_some() {
                    return Err(SqlError::Exec(
                        "ESCAPE expression must be a single character".into(),
                    ));
                }
                Some(ch)
            } else {
                None
            };
            if pat.is_null() || val.is_null() {
                return Ok(Value::Null);
            }
            let matched = sqlite_like(&value_to_string(&val), &value_to_string(&pat), esc);
            Ok(Value::Integer(if matched { 1 } else { 0 }))
        }
        "GLOB" => {
            if args.len() != 2 {
                return Err(SqlError::Bind(
                    "GLOB() requires exactly 2 arguments".into(),
                ));
            }
            let pat = eval_expr(&args[0], ctx)?;
            let val = eval_expr(&args[1], ctx)?;
            if pat.is_null() || val.is_null() {
                return Ok(Value::Null);
            }
            let matched = sqlite_glob(&value_to_string(&val), &value_to_string(&pat));
            Ok(Value::Integer(if matched { 1 } else { 0 }))
        }
        "MIN" | "MAX" => {
            if args.len() < 2 {
                return Err(SqlError::Exec(format!(
                    "aggregate function '{name}' is not yet supported in MVP executor"
                )));
            }
            let is_max = name == "MAX";
            let mut best = eval_expr(&args[0], ctx)?;
            if best.is_null() {
                return Ok(Value::Null);
            }
            for arg in &args[1..] {
                let v = eval_expr(arg, ctx)?;
                if v.is_null() {
                    return Ok(Value::Null);
                }
                let ord = compare_value(&v, &best);
                if (is_max && ord == std::cmp::Ordering::Greater)
                    || (!is_max && ord == std::cmp::Ordering::Less)
                {
                    best = v;
                }
            }
            Ok(best)
        }
        other => Err(SqlError::Exec(format!("no such function: {other}"))),
    }
}

/// Exact SQLite `ROUND(val, digits)` matching SQLite's decimal-formatted
/// round-half-away-from-zero semantics on IEEE-754 binary64 values.
fn sqlite_round(val: f64, digits: i32) -> f64 {
    if !val.is_finite() || val.abs() >= 4503599627370496.0 {
        return val;
    }
    if digits <= 0 {
        return val.round();
    }
    let neg = val.is_sign_negative();
    let d = (digits as usize).min(30);
    let prec = d + 25;
    let formatted = format!("{:.prec$}", val.abs());
    let Some((int_str, frac_str)) = formatted.split_once('.') else {
        return val;
    };
    let frac_bytes = frac_str.as_bytes();
    if frac_bytes.len() <= d {
        return val;
    }
    let round_up = frac_bytes[d] >= b'5';
    let mut int_digits: Vec<u8> = int_str.bytes().collect();
    let mut frac_digits: Vec<u8> = frac_bytes[..d].to_vec();
    if round_up {
        let mut carry = true;
        for b in frac_digits.iter_mut().rev() {
            if !carry {
                break;
            }
            if *b == b'9' {
                *b = b'0';
            } else {
                *b += 1;
                carry = false;
            }
        }
        if carry {
            for b in int_digits.iter_mut().rev() {
                if !carry {
                    break;
                }
                if *b == b'9' {
                    *b = b'0';
                } else {
                    *b += 1;
                    carry = false;
                }
            }
            if carry {
                int_digits.insert(0, b'1');
            }
        }
    }
    let mut out = String::with_capacity(int_digits.len() + 1 + frac_digits.len() + 1);
    if neg {
        out.push('-');
    }
    out.push_str(&String::from_utf8_lossy(&int_digits));
    out.push('.');
    out.push_str(&String::from_utf8_lossy(&frac_digits));
    out.parse::<f64>().unwrap_or(val)
}
