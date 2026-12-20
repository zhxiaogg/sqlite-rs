//! Schema name resolution, column/`rowid` binding, type-affinity metadata,
//! wildcard expansion, and expression validation for `vsqlite-sql`.

use std::collections::HashSet;

use crate::ast::{
    BeginStmt, BinaryOp, ColumnConstraint, ConflictAction, CreateTableStmt, DeleteStmt,
    DropTableStmt, Expr, FunctionArgs, InsertSource, InsertStmt, NullsOrder, OrderByItem,
    PragmaStmt, SelectItem, SelectStmt, SortOrder, Statement, TableRef, UnaryOp, UpdateStmt,
};
use crate::catalog::{Catalog, SchemaColumn, TableSchema};
use crate::value::{Affinity, Value};
use crate::SqlError;

/// Resolved target of a column reference within a bound table row.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ColumnTarget {
    /// Physical column slot in the decoded table record (0-based).
    Slot(usize),
    /// Implicit B-tree `rowid` (or an `INTEGER PRIMARY KEY` column alias).
    Rowid,
}

/// Resolved, validated SQL expression tree.
#[derive(Debug, Clone, PartialEq)]
pub enum BoundExpr {
    Literal(Value),
    Column(ColumnTarget),
    /// 0-based positional parameter index.
    Param(usize),
    UnaryOp {
        op: UnaryOp,
        expr: Box<BoundExpr>,
    },
    BinaryOp {
        left: Box<BoundExpr>,
        op: BinaryOp,
        right: Box<BoundExpr>,
    },
    IsNull {
        expr: Box<BoundExpr>,
        negated: bool,
    },
    Between {
        expr: Box<BoundExpr>,
        low: Box<BoundExpr>,
        high: Box<BoundExpr>,
        negated: bool,
    },
    InList {
        expr: Box<BoundExpr>,
        list: Vec<BoundExpr>,
        negated: bool,
    },
    Like {
        expr: Box<BoundExpr>,
        pattern: Box<BoundExpr>,
        escape: Option<Box<BoundExpr>>,
        negated: bool,
    },
    Case {
        operand: Option<Box<BoundExpr>>,
        when_clauses: Vec<(BoundExpr, BoundExpr)>,
        else_clause: Option<Box<BoundExpr>>,
    },
    Cast {
        expr: Box<BoundExpr>,
        affinity: Affinity,
        target_type: String,
    },
    FunctionCall {
        name: String,
        args: Vec<BoundExpr>,
        is_wildcard: bool,
    },
}

/// Bound table metadata resolved from the [`Catalog`] (or virtual `sqlite_schema`).
#[derive(Debug, Clone, PartialEq)]
pub struct BoundTable {
    pub name: String,
    pub alias: String,
    pub rootpage: u32,
    pub columns: Vec<BoundColumn>,
    /// Index of the `INTEGER PRIMARY KEY` column (if any), which aliases `rowid`.
    pub ipk_index: Option<usize>,
}

/// Bound column metadata including affinity, constraints, and optional default expression.
#[derive(Debug, Clone, PartialEq)]
pub struct BoundColumn {
    pub name: String,
    pub affinity: Affinity,
    pub is_integer_primary_key: bool,
    pub not_null: bool,
    pub default_expr: Option<BoundExpr>,
}

impl BoundTable {
    /// Resolves a column name (or `rowid`/`_rowid_`/`oid` unless shadowed by an
    /// explicit column of the same name).
    pub fn resolve_column(&self, col_name: &str) -> Option<(ColumnTarget, Option<Affinity>)> {
        for (idx, col) in self.columns.iter().enumerate() {
            if col.name.eq_ignore_ascii_case(col_name) {
                if col.is_integer_primary_key {
                    return Some((ColumnTarget::Rowid, Some(Affinity::Integer)));
                }
                return Some((ColumnTarget::Slot(idx), Some(col.affinity)));
            }
        }
        if is_rowid_alias(col_name) {
            return Some((ColumnTarget::Rowid, Some(Affinity::Integer)));
        }
        None
    }
}

/// Returns `true` if `name` is one of SQLite's built-in rowid aliases.
pub fn is_rowid_alias(name: &str) -> bool {
    name.eq_ignore_ascii_case("rowid")
        || name.eq_ignore_ascii_case("_rowid_")
        || name.eq_ignore_ascii_case("oid")
}

/// A single bound projection item in `SELECT`.
#[derive(Debug, Clone, PartialEq)]
pub struct BoundProjection {
    pub name: String,
    pub expr: BoundExpr,
}

/// A bound `ORDER BY` key.
#[derive(Debug, Clone, PartialEq)]
pub struct BoundOrderBy {
    pub expr: BoundExpr,
    pub order: SortOrder,
    pub nulls: Option<NullsOrder>,
}

/// Bound `SELECT` statement.
#[derive(Debug, Clone, PartialEq)]
pub struct BoundSelect {
    pub distinct: bool,
    pub from: Option<BoundTable>,
    pub projections: Vec<BoundProjection>,
    pub where_clause: Option<BoundExpr>,
    pub order_by: Vec<BoundOrderBy>,
    pub limit: Option<BoundExpr>,
    pub offset: Option<BoundExpr>,
}

/// Bound target for an `INSERT` column position.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum InsertTarget {
    /// Physical column index.
    Column(usize),
    /// Explicit `rowid` / `_rowid_` / `oid` (when no column has that name).
    Rowid,
}

/// Bound `INSERT` source.
#[derive(Debug, Clone, PartialEq)]
pub enum BoundInsertSource {
    Values(Vec<Vec<BoundExpr>>),
    Select(Box<BoundSelect>),
    DefaultValues,
}

/// Bound `INSERT` statement.
#[derive(Debug, Clone, PartialEq)]
pub struct BoundInsert {
    pub or_action: Option<ConflictAction>,
    pub table: BoundTable,
    pub targets: Vec<InsertTarget>,
    pub source: BoundInsertSource,
}

/// Bound `UPDATE` assignment.
#[derive(Debug, Clone, PartialEq)]
pub struct BoundAssignment {
    pub target: ColumnTarget,
    pub column_index: Option<usize>,
    pub affinity: Affinity,
    pub expr: BoundExpr,
}

/// Bound `UPDATE` statement.
#[derive(Debug, Clone, PartialEq)]
pub struct BoundUpdate {
    pub or_action: Option<ConflictAction>,
    pub table: BoundTable,
    pub assignments: Vec<BoundAssignment>,
    pub where_clause: Option<BoundExpr>,
}

/// Bound `DELETE` statement.
#[derive(Debug, Clone, PartialEq)]
pub struct BoundDelete {
    pub table: BoundTable,
    pub where_clause: Option<BoundExpr>,
}

/// Bound `CREATE TABLE` statement.
#[derive(Debug, Clone, PartialEq)]
pub struct BoundCreateTable {
    pub stmt: CreateTableStmt,
    pub already_exists: bool,
}

/// Bound `DROP TABLE` statement.
#[derive(Debug, Clone, PartialEq)]
pub struct BoundDropTable {
    pub name: String,
    pub if_exists: bool,
    pub existing: Option<TableSchema>,
    pub schema_rowid: Option<i64>,
}

/// Top-level bound statement ready for planning/execution.
#[derive(Debug, Clone, PartialEq)]
pub enum BoundStatement {
    Select(BoundSelect),
    Insert(BoundInsert),
    Update(BoundUpdate),
    Delete(BoundDelete),
    CreateTable(BoundCreateTable),
    DropTable(BoundDropTable),
    Begin(BeginStmt),
    Commit,
    Rollback,
    Pragma(PragmaStmt),
}

/// Tracks sequential positional parameter numbering (`?` / `?N`) across a statement.
#[derive(Debug, Default)]
pub struct ParamBinder {
    next_index: usize,
    max_index: usize,
}

impl ParamBinder {
    fn bind_param(&mut self, name: &Option<String>) -> Result<usize, SqlError> {
        match name {
            None => {
                let idx = self.next_index;
                self.next_index += 1;
                if self.next_index > self.max_index {
                    self.max_index = self.next_index;
                }
                Ok(idx)
            }
            Some(spec) => {
                if let Some(num_str) = spec.strip_prefix('?') {
                    let n: usize = num_str.parse().map_err(|_| {
                        SqlError::Bind(format!("invalid positional parameter '{spec}'"))
                    })?;
                    if n == 0 {
                        return Err(SqlError::Bind(
                            "positional parameter index must be >= 1".into(),
                        ));
                    }
                    let idx = n - 1;
                    self.next_index = n;
                    if n > self.max_index {
                        self.max_index = n;
                    }
                    Ok(idx)
                } else {
                    Err(SqlError::Bind(format!(
                        "named parameters ('{spec}') are not yet supported; use positional '?'"
                    )))
                }
            }
        }
    }
}

/// Binds a parsed [`Statement`] against the current [`Catalog`], returning the
/// bound statement and total positional parameter count.
pub fn bind_statement(
    stmt: &Statement,
    catalog: &Catalog,
) -> Result<(BoundStatement, usize), SqlError> {
    let mut params = ParamBinder::default();
    let bound = match stmt {
        Statement::Select(s) => BoundStatement::Select(bind_select(s, catalog, &mut params)?),
        Statement::Insert(i) => BoundStatement::Insert(bind_insert(i, catalog, &mut params)?),
        Statement::Update(u) => BoundStatement::Update(bind_update(u, catalog, &mut params)?),
        Statement::Delete(d) => BoundStatement::Delete(bind_delete(d, catalog, &mut params)?),
        Statement::CreateTable(c) => BoundStatement::CreateTable(bind_create_table(c, catalog)?),
        Statement::DropTable(d) => BoundStatement::DropTable(bind_drop_table(d, catalog)?),
        Statement::Begin(b) => BoundStatement::Begin(*b),
        Statement::Commit => BoundStatement::Commit,
        Statement::Rollback => BoundStatement::Rollback,
        Statement::Pragma(p) => BoundStatement::Pragma(p.clone()),
        other => {
            return Err(SqlError::Exec(format!(
                "statement type not yet supported in MVP executor: {other:?}"
            )));
        }
    };
    Ok((bound, params.max_index))
}

/// Resolves a table from the catalog (or the built-in `sqlite_schema` / `sqlite_master` table).
pub fn resolve_bound_table(
    name: &str,
    alias: Option<&str>,
    catalog: &Catalog,
) -> Result<BoundTable, SqlError> {
    if name.eq_ignore_ascii_case("sqlite_schema") || name.eq_ignore_ascii_case("sqlite_master") {
        let cols = vec![
            BoundColumn {
                name: "type".into(),
                affinity: Affinity::Text,
                is_integer_primary_key: false,
                not_null: false,
                default_expr: None,
            },
            BoundColumn {
                name: "name".into(),
                affinity: Affinity::Text,
                is_integer_primary_key: false,
                not_null: false,
                default_expr: None,
            },
            BoundColumn {
                name: "tbl_name".into(),
                affinity: Affinity::Text,
                is_integer_primary_key: false,
                not_null: false,
                default_expr: None,
            },
            BoundColumn {
                name: "rootpage".into(),
                affinity: Affinity::Integer,
                is_integer_primary_key: false,
                not_null: false,
                default_expr: None,
            },
            BoundColumn {
                name: "sql".into(),
                affinity: Affinity::Text,
                is_integer_primary_key: false,
                not_null: false,
                default_expr: None,
            },
        ];
        return Ok(BoundTable {
            name: "sqlite_schema".into(),
            alias: alias.unwrap_or("sqlite_schema").to_string(),
            rootpage: 1,
            columns: cols,
            ipk_index: None,
        });
    }

    let schema = catalog
        .table(name)
        .ok_or_else(|| SqlError::Bind(format!("no such table: {name}")))?;
    if schema.without_rowid {
        return Err(SqlError::Exec(format!(
            "WITHOUT ROWID table '{}' is not supported in MVP executor",
            schema.name
        )));
    }
    build_bound_table(schema, alias)
}

fn build_bound_table(schema: &TableSchema, alias: Option<&str>) -> Result<BoundTable, SqlError> {
    let mut columns = Vec::with_capacity(schema.columns.len());
    let mut ipk_index = None;
    let mut dummy_params = ParamBinder::default();

    for (idx, col) in schema.columns.iter().enumerate() {
        if col.is_integer_primary_key {
            ipk_index = Some(idx);
        }
        let default_expr = find_default_expr(schema, idx)
            .map(|e| bind_expr(e, None, &mut dummy_params))
            .transpose()?;
        columns.push(BoundColumn {
            name: col.name.clone(),
            affinity: col.affinity,
            is_integer_primary_key: col.is_integer_primary_key,
            not_null: col.not_null,
            default_expr,
        });
    }

    Ok(BoundTable {
        name: schema.name.clone(),
        alias: alias.unwrap_or(&schema.name).to_string(),
        rootpage: schema.rootpage,
        columns,
        ipk_index,
    })
}

fn find_default_expr(schema: &TableSchema, col_idx: usize) -> Option<&Expr> {
    let def = schema.ddl.columns.get(col_idx)?;
    for c in &def.constraints {
        if let ColumnConstraint::Default(expr) = c {
            return Some(expr);
        }
    }
    None
}

fn bind_select(
    stmt: &SelectStmt,
    catalog: &Catalog,
    params: &mut ParamBinder,
) -> Result<BoundSelect, SqlError> {
    if !stmt.joins.is_empty() {
        return Err(SqlError::Exec(
            "JOIN clauses are not yet supported in MVP executor (Phase 3.3)".into(),
        ));
    }
    if !stmt.group_by.is_empty() || stmt.having.is_some() {
        return Err(SqlError::Exec(
            "GROUP BY / HAVING clauses are not yet supported in MVP executor (Phase 3.3)".into(),
        ));
    }

    let from = match &stmt.from {
        None => None,
        Some(TableRef::Table { name, alias }) => {
            Some(resolve_bound_table(name, alias.as_deref(), catalog)?)
        }
        Some(TableRef::Subquery { .. }) => {
            return Err(SqlError::Exec(
                "FROM subqueries are not yet supported in MVP executor".into(),
            ));
        }
    };

    let mut projections = Vec::new();
    for item in &stmt.columns {
        match item {
            SelectItem::Wildcard => {
                let tbl = from.as_ref().ok_or_else(|| {
                    SqlError::Bind("no tables specified for SELECT *".into())
                })?;
                expand_wildcard(tbl, &mut projections);
            }
            SelectItem::QualifiedWildcard(qualifier) => {
                let tbl = from.as_ref().ok_or_else(|| {
                    SqlError::Bind(format!("no such table: {qualifier}"))
                })?;
                if !tbl.alias.eq_ignore_ascii_case(qualifier)
                    && !tbl.name.eq_ignore_ascii_case(qualifier)
                {
                    return Err(SqlError::Bind(format!("no such table: {qualifier}")));
                }
                expand_wildcard(tbl, &mut projections);
            }
            SelectItem::Expr { expr, alias } => {
                let bound = bind_expr(expr, from.as_ref(), params)?;
                let name = alias
                    .clone()
                    .unwrap_or_else(|| default_expr_name(expr));
                projections.push(BoundProjection { name, expr: bound });
            }
        }
    }

    if projections.is_empty() {
        return Err(SqlError::Bind("SELECT list cannot be empty".into()));
    }

    let where_clause = stmt
        .where_clause
        .as_ref()
        .map(|e| bind_expr(e, from.as_ref(), params))
        .transpose()?;

    let mut order_by = Vec::with_capacity(stmt.order_by.len());
    for item in &stmt.order_by {
        let bound_expr = bind_order_by_expr(item, from.as_ref(), &projections, params)?;
        order_by.push(BoundOrderBy {
            expr: bound_expr,
            order: item.order.unwrap_or(SortOrder::Asc),
            nulls: item.nulls,
        });
    }

    let limit = stmt
        .limit
        .as_ref()
        .map(|e| bind_expr(e, None, params))
        .transpose()?;
    let offset = stmt
        .offset
        .as_ref()
        .map(|e| bind_expr(e, None, params))
        .transpose()?;

    Ok(BoundSelect {
        distinct: stmt.distinct,
        from,
        projections,
        where_clause,
        order_by,
        limit,
        offset,
    })
}

fn expand_wildcard(tbl: &BoundTable, out: &mut Vec<BoundProjection>) {
    for (idx, col) in tbl.columns.iter().enumerate() {
        let target = if col.is_integer_primary_key {
            ColumnTarget::Rowid
        } else {
            ColumnTarget::Slot(idx)
        };
        out.push(BoundProjection {
            name: col.name.clone(),
            expr: BoundExpr::Column(target),
        });
    }
}

fn bind_order_by_expr(
    item: &OrderByItem,
    table: Option<&BoundTable>,
    projections: &[BoundProjection],
    params: &mut ParamBinder,
) -> Result<BoundExpr, SqlError> {
    // Support 1-based ordinal `ORDER BY 1`
    if let Expr::Literal(Value::Integer(ord)) = &item.expr {
        let idx = usize::try_from(*ord).ok().and_then(|n| n.checked_sub(1));
        if let Some(i) = idx {
            if let Some(proj) = projections.get(i) {
                return Ok(proj.expr.clone());
            }
        }
        return Err(SqlError::Bind(format!(
            "ORDER BY term out of range: {ord} (must be between 1 and {})",
            projections.len()
        )));
    }
    // Check if unqualified column matches a projection alias first (if not a table column)
    if let Expr::ColumnRef {
        table: None,
        column,
    } = &item.expr
    {
        if let Some(tbl) = table {
            if tbl.resolve_column(column).is_some() {
                return bind_expr(&item.expr, table, params);
            }
        }
        for proj in projections {
            if proj.name.eq_ignore_ascii_case(column) {
                return Ok(proj.expr.clone());
            }
        }
    }
    bind_expr(&item.expr, table, params)
}

fn bind_insert(
    stmt: &InsertStmt,
    catalog: &Catalog,
    params: &mut ParamBinder,
) -> Result<BoundInsert, SqlError> {
    if stmt.table.eq_ignore_ascii_case("sqlite_schema")
        || stmt.table.eq_ignore_ascii_case("sqlite_master")
    {
        return Err(SqlError::Bind(
            "table sqlite_schema may not be modified".into(),
        ));
    }
    let table = resolve_bound_table(&stmt.table, None, catalog)?;

    let targets = if stmt.columns.is_empty() {
        (0..table.columns.len())
            .map(InsertTarget::Column)
            .collect::<Vec<_>>()
    } else {
        let mut seen = HashSet::new();
        let mut out = Vec::with_capacity(stmt.columns.len());
        for col_name in &stmt.columns {
            let lower = col_name.to_ascii_lowercase();
            if !seen.insert(lower) {
                return Err(SqlError::Bind(format!(
                    "duplicate column name in INSERT: {col_name}"
                )));
            }
            if let Some(pos) = table
                .columns
                .iter()
                .position(|c| c.name.eq_ignore_ascii_case(col_name))
            {
                out.push(InsertTarget::Column(pos));
            } else if is_rowid_alias(col_name) {
                out.push(InsertTarget::Rowid);
            } else {
                return Err(SqlError::Bind(format!(
                    "table {} has no column named {col_name}",
                    table.name
                )));
            }
        }
        out
    };

    let source = match &stmt.source {
        InsertSource::DefaultValues => {
            if !stmt.columns.is_empty() {
                return Err(SqlError::Bind(
                    "DEFAULT VALUES cannot be combined with a column list".into(),
                ));
            }
            BoundInsertSource::DefaultValues
        }
        InsertSource::Values(rows) => {
            let mut bound_rows = Vec::with_capacity(rows.len());
            for row in rows {
                if row.len() != targets.len() {
                    return Err(SqlError::Bind(format!(
                        "{} values for {} columns",
                        row.len(),
                        targets.len()
                    )));
                }
                let mut bound_row = Vec::with_capacity(row.len());
                for expr in row {
                    bound_row.push(bind_expr(expr, None, params)?);
                }
                bound_rows.push(bound_row);
            }
            BoundInsertSource::Values(bound_rows)
        }
        InsertSource::Select(sel) => {
            let bound_sel = bind_select(sel, catalog, params)?;
            if bound_sel.projections.len() != targets.len() {
                return Err(SqlError::Bind(format!(
                    "INSERT SELECT returns {} columns, expected {}",
                    bound_sel.projections.len(),
                    targets.len()
                )));
            }
            BoundInsertSource::Select(Box::new(bound_sel))
        }
    };

    Ok(BoundInsert {
        or_action: stmt.or_action,
        table,
        targets,
        source,
    })
}

fn bind_update(
    stmt: &UpdateStmt,
    catalog: &Catalog,
    params: &mut ParamBinder,
) -> Result<BoundUpdate, SqlError> {
    if stmt.table.eq_ignore_ascii_case("sqlite_schema")
        || stmt.table.eq_ignore_ascii_case("sqlite_master")
    {
        return Err(SqlError::Bind(
            "table sqlite_schema may not be modified".into(),
        ));
    }
    let table = resolve_bound_table(&stmt.table, None, catalog)?;
    if stmt.assignments.is_empty() {
        return Err(SqlError::Bind("UPDATE requires at least one assignment".into()));
    }

    let mut assignments = Vec::with_capacity(stmt.assignments.len());
    for assign in &stmt.assignments {
        let (target, affinity) = table.resolve_column(&assign.column).ok_or_else(|| {
            SqlError::Bind(format!(
                "no such column: {} in table {}",
                assign.column, table.name
            ))
        })?;
        let column_index = table
            .columns
            .iter()
            .position(|c| c.name.eq_ignore_ascii_case(&assign.column));
        let expr = bind_expr(&assign.value, Some(&table), params)?;
        assignments.push(BoundAssignment {
            target,
            column_index,
            affinity: affinity.unwrap_or(Affinity::Blob),
            expr,
        });
    }

    let where_clause = stmt
        .where_clause
        .as_ref()
        .map(|e| bind_expr(e, Some(&table), params))
        .transpose()?;

    Ok(BoundUpdate {
        or_action: stmt.or_action,
        table,
        assignments,
        where_clause,
    })
}

fn bind_delete(
    stmt: &DeleteStmt,
    catalog: &Catalog,
    params: &mut ParamBinder,
) -> Result<BoundDelete, SqlError> {
    if stmt.table.eq_ignore_ascii_case("sqlite_schema")
        || stmt.table.eq_ignore_ascii_case("sqlite_master")
    {
        return Err(SqlError::Bind(
            "table sqlite_schema may not be modified".into(),
        ));
    }
    let table = resolve_bound_table(&stmt.table, None, catalog)?;
    let where_clause = stmt
        .where_clause
        .as_ref()
        .map(|e| bind_expr(e, Some(&table), params))
        .transpose()?;
    Ok(BoundDelete {
        table,
        where_clause,
    })
}

fn bind_create_table(
    stmt: &CreateTableStmt,
    catalog: &Catalog,
) -> Result<BoundCreateTable, SqlError> {
    if stmt.temporary {
        return Err(SqlError::Exec(
            "TEMPORARY tables are not supported in MVP executor".into(),
        ));
    }
    if stmt.without_rowid {
        return Err(SqlError::Exec(
            "WITHOUT ROWID tables are not supported in MVP executor".into(),
        ));
    }
    if stmt.name.to_ascii_lowercase().starts_with("sqlite_") {
        return Err(SqlError::Bind(format!(
            "object name reserved for internal use: {}",
            stmt.name
        )));
    }
    if stmt.columns.is_empty() {
        return Err(SqlError::Bind(
            "CREATE TABLE must define at least one column".into(),
        ));
    }
    let mut seen = HashSet::new();
    for col in &stmt.columns {
        let lower = col.name.to_ascii_lowercase();
        if !seen.insert(lower) {
            return Err(SqlError::Bind(format!(
                "duplicate column name: {}",
                col.name
            )));
        }
    }

    let already_exists = catalog.table(&stmt.name).is_some()
        || catalog.view(&stmt.name).is_some()
        || catalog.index(&stmt.name).is_some();
    if already_exists && !stmt.if_not_exists {
        return Err(SqlError::Bind(format!(
            "table {} already exists",
            stmt.name
        )));
    }

    Ok(BoundCreateTable {
        stmt: stmt.clone(),
        already_exists,
    })
}

fn bind_drop_table(
    stmt: &DropTableStmt,
    catalog: &Catalog,
) -> Result<BoundDropTable, SqlError> {
    if stmt.name.eq_ignore_ascii_case("sqlite_schema")
        || stmt.name.eq_ignore_ascii_case("sqlite_master")
    {
        return Err(SqlError::Bind(
            "table sqlite_schema may not be dropped".into(),
        ));
    }
    let existing = catalog.table(&stmt.name).cloned();
    if existing.is_none() && !stmt.if_exists {
        return Err(SqlError::Bind(format!("no such table: {}", stmt.name)));
    }
    let schema_rowid = existing.as_ref().and_then(|tbl| {
        catalog
            .entries()
            .iter()
            .find(|e| {
                e.kind == crate::catalog::SchemaObjectKind::Table
                    && e.name.eq_ignore_ascii_case(&tbl.name)
            })
            .map(|e| e.rowid)
    });

    Ok(BoundDropTable {
        name: stmt.name.clone(),
        if_exists: stmt.if_exists,
        existing,
        schema_rowid,
    })
}

/// Binds an AST expression against an optional table scope and parameter binder.
pub fn bind_expr(
    expr: &Expr,
    table: Option<&BoundTable>,
    params: &mut ParamBinder,
) -> Result<BoundExpr, SqlError> {
    match expr {
        Expr::Literal(v) => Ok(BoundExpr::Literal(v.clone())),
        Expr::ColumnRef {
            table: qualifier,
            column,
        } => {
            let tbl = table.ok_or_else(|| {
                SqlError::Bind(format!("no such column: {column}"))
            })?;
            if let Some(q) = qualifier {
                if !tbl.alias.eq_ignore_ascii_case(q) && !tbl.name.eq_ignore_ascii_case(q) {
                    return Err(SqlError::Bind(format!("no such column: {q}.{column}")));
                }
            }
            let (target, _) = tbl.resolve_column(column).ok_or_else(|| {
                SqlError::Bind(format!("no such column: {column}"))
            })?;
            Ok(BoundExpr::Column(target))
        }
        Expr::Param(name) => Ok(BoundExpr::Param(params.bind_param(name)?)),
        Expr::UnaryOp { op, expr } => Ok(BoundExpr::UnaryOp {
            op: *op,
            expr: Box::new(bind_expr(expr, table, params)?),
        }),
        Expr::BinaryOp { left, op, right } => Ok(BoundExpr::BinaryOp {
            left: Box::new(bind_expr(left, table, params)?),
            op: *op,
            right: Box::new(bind_expr(right, table, params)?),
        }),
        Expr::IsNull { expr, negated } => Ok(BoundExpr::IsNull {
            expr: Box::new(bind_expr(expr, table, params)?),
            negated: *negated,
        }),
        Expr::Between {
            expr,
            low,
            high,
            negated,
        } => Ok(BoundExpr::Between {
            expr: Box::new(bind_expr(expr, table, params)?),
            low: Box::new(bind_expr(low, table, params)?),
            high: Box::new(bind_expr(high, table, params)?),
            negated: *negated,
        }),
        Expr::InList {
            expr,
            list,
            negated,
        } => {
            let b_expr = bind_expr(expr, table, params)?;
            let mut b_list = Vec::with_capacity(list.len());
            for item in list {
                b_list.push(bind_expr(item, table, params)?);
            }
            Ok(BoundExpr::InList {
                expr: Box::new(b_expr),
                list: b_list,
                negated: *negated,
            })
        }
        Expr::Like {
            expr,
            pattern,
            escape,
            negated,
        } => Ok(BoundExpr::Like {
            expr: Box::new(bind_expr(expr, table, params)?),
            pattern: Box::new(bind_expr(pattern, table, params)?),
            escape: escape
                .as_ref()
                .map(|e| bind_expr(e, table, params).map(Box::new))
                .transpose()?,
            negated: *negated,
        }),
        Expr::Case {
            operand,
            when_clauses,
            else_clause,
        } => {
            let b_op = operand
                .as_ref()
                .map(|e| bind_expr(e, table, params).map(Box::new))
                .transpose()?;
            let mut b_whens = Vec::with_capacity(when_clauses.len());
            for (w, t) in when_clauses {
                b_whens.push((
                    bind_expr(w, table, params)?,
                    bind_expr(t, table, params)?,
                ));
            }
            let b_else = else_clause
                .as_ref()
                .map(|e| bind_expr(e, table, params).map(Box::new))
                .transpose()?;
            Ok(BoundExpr::Case {
                operand: b_op,
                when_clauses: b_whens,
                else_clause: b_else,
            })
        }
        Expr::Cast { expr, type_name } => Ok(BoundExpr::Cast {
            expr: Box::new(bind_expr(expr, table, params)?),
            affinity: Affinity::from_type_name(type_name),
            target_type: type_name.clone(),
        }),
        Expr::FunctionCall {
            name,
            args,
            distinct: _,
        } => {
            let (b_args, is_wildcard) = match args {
                FunctionArgs::Wildcard => (Vec::new(), true),
                FunctionArgs::Exprs(exprs) => {
                    let mut out = Vec::with_capacity(exprs.len());
                    for e in exprs {
                        out.push(bind_expr(e, table, params)?);
                    }
                    (out, false)
                }
            };
            Ok(BoundExpr::FunctionCall {
                name: name.to_ascii_uppercase(),
                args: b_args,
                is_wildcard,
            })
        }
        Expr::Collate { expr, .. } => bind_expr(expr, table, params),
        Expr::Parenthesized(inner) => bind_expr(inner, table, params),
        Expr::Subquery(_) | Expr::Exists { .. } | Expr::InSubquery { .. } => Err(SqlError::Exec(
            "subquery expressions are not yet supported in MVP executor".into(),
        )),
    }
}

/// Generates a readable default output column name for an unaliased SELECT expression.
fn default_expr_name(expr: &Expr) -> String {
    match expr {
        Expr::ColumnRef { column, .. } => column.clone(),
        Expr::Literal(v) => format!("{v}"),
        Expr::FunctionCall { name, .. } => format!("{name}(...)"),
        Expr::Parenthesized(inner) => default_expr_name(inner),
        _ => "?column?".into(),
    }
}

/// Helper to build a [`BoundTable`] from a [`TableSchema`] (used by tests/exec).
pub fn bound_table_from_schema(schema: &TableSchema) -> Result<BoundTable, SqlError> {
    build_bound_table(schema, None)
}

/// Helper to check whether a [`SchemaColumn`] list has an `INTEGER PRIMARY KEY`.
pub fn find_ipk_column(columns: &[SchemaColumn]) -> Option<usize> {
    columns.iter().position(|c| c.is_integer_primary_key)
}
