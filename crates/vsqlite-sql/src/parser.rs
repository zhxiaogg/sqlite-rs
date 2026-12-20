//! Recursive-descent SQLite3-dialect SQL parser.
//!
//! Enforces a strict recursion depth bound ([`MAX_PARSE_DEPTH`]) and never
//! panics on malformed or adversarial SQL input.

use crate::ast::*;
use crate::lexer::{tokenize, Token, TokenKind};
use crate::value::Value;
use crate::SqlError;

/// Maximum recursion depth for nested expressions and subqueries.
pub const MAX_PARSE_DEPTH: usize = 64;

/// Parses one or more semicolon-separated SQL statements.
pub fn parse_sql(sql: &str) -> Result<Vec<Statement>, SqlError> {
    let tokens = tokenize(sql)?;
    let mut parser = Parser::new(sql, tokens);
    let mut stmts = Vec::new();
    while !parser.is_eof() {
        while parser.consume_if(&TokenKind::Semicolon) {}
        if parser.is_eof() {
            break;
        }
        stmts.push(parser.parse_statement()?);
        if !parser.is_eof() && !parser.consume_if(&TokenKind::Semicolon) {
            return Err(parser.err("expected ';' or end of input after statement"));
        }
    }
    Ok(stmts)
}

/// Parses a single SQL statement (optional trailing semicolon permitted).
pub fn parse_statement(sql: &str) -> Result<Statement, SqlError> {
    let mut stmts = parse_sql(sql)?;
    if stmts.len() != 1 {
        return Err(SqlError::Syntax(format!(
            "expected exactly 1 SQL statement, found {}",
            stmts.len()
        )));
    }
    Ok(stmts.remove(0))
}

struct Parser<'a> {
    input: &'a str,
    tokens: Vec<Token>,
    pos: usize,
    depth: usize,
}

impl<'a> Parser<'a> {
    fn new(input: &'a str, tokens: Vec<Token>) -> Self {
        Self {
            input,
            tokens,
            pos: 0,
            depth: 0,
        }
    }

    fn current_span_start(&self) -> usize {
        self.tokens
            .get(self.pos)
            .map(|t| t.span.start)
            .unwrap_or(self.input.len())
    }

    fn prev_span_end(&self) -> usize {
        if self.pos > 0 {
            self.tokens
                .get(self.pos - 1)
                .map(|t| t.span.end)
                .unwrap_or(self.input.len())
        } else {
            0
        }
    }

    #[inline]
    fn peek(&self) -> &TokenKind {
        self.tokens
            .get(self.pos)
            .map(|t| &t.kind)
            .unwrap_or(&TokenKind::Eof)
    }

    #[inline]
    fn peek_offset(&self, offset: usize) -> &TokenKind {
        self.tokens
            .get(self.pos.saturating_add(offset))
            .map(|t| &t.kind)
            .unwrap_or(&TokenKind::Eof)
    }

    #[inline]
    fn is_eof(&self) -> bool {
        matches!(self.peek(), TokenKind::Eof)
    }

    fn advance(&mut self) -> TokenKind {
        let kind = self.peek().clone();
        if self.pos < self.tokens.len() && !matches!(kind, TokenKind::Eof) {
            self.pos += 1;
        }
        kind
    }

    fn err(&self, msg: &str) -> SqlError {
        let span = self
            .tokens
            .get(self.pos)
            .map(|t| t.span.start)
            .unwrap_or(0);
        SqlError::Syntax(format!("{msg} at byte {span} (found {:?})", self.peek()))
    }

    fn enter_depth(&mut self) -> Result<(), SqlError> {
        if self.depth >= MAX_PARSE_DEPTH {
            return Err(SqlError::Syntax(format!(
                "maximum SQL parse nesting depth ({MAX_PARSE_DEPTH}) exceeded"
            )));
        }
        self.depth += 1;
        Ok(())
    }

    fn leave_depth(&mut self) {
        self.depth = self.depth.saturating_sub(1);
    }

    fn check_kw(&self, kw: &str) -> bool {
        matches!(self.peek(), TokenKind::Ident(s) if s.eq_ignore_ascii_case(kw))
    }

    fn check_kw_at(&self, offset: usize, kw: &str) -> bool {
        matches!(self.peek_offset(offset), TokenKind::Ident(s) if s.eq_ignore_ascii_case(kw))
    }

    fn consume_kw(&mut self, kw: &str) -> bool {
        if self.check_kw(kw) {
            self.advance();
            true
        } else {
            false
        }
    }

    fn expect_kw(&mut self, kw: &str) -> Result<(), SqlError> {
        if self.consume_kw(kw) {
            Ok(())
        } else {
            Err(self.err(&format!("expected keyword '{kw}'")))
        }
    }

    fn consume_if(&mut self, kind: &TokenKind) -> bool {
        if self.peek() == kind {
            self.advance();
            true
        } else {
            false
        }
    }

    fn expect(&mut self, kind: &TokenKind) -> Result<(), SqlError> {
        if self.consume_if(kind) {
            Ok(())
        } else {
            Err(self.err(&format!("expected {kind:?}")))
        }
    }

    fn parse_ident(&mut self) -> Result<String, SqlError> {
        match self.peek().clone() {
            TokenKind::Ident(s) | TokenKind::QuotedIdent(s) => {
                self.advance();
                Ok(s)
            }
            _ => Err(self.err("expected identifier")),
        }
    }

    /// Parses a possibly schema-qualified object name (e.g. `main.tbl` or `tbl`),
    /// returning the table/object name (or `schema.name` if qualified).
    fn parse_object_name(&mut self) -> Result<String, SqlError> {
        let first = self.parse_ident()?;
        if self.consume_if(&TokenKind::Dot) {
            let second = self.parse_ident()?;
            Ok(format!("{first}.{second}"))
        } else {
            Ok(first)
        }
    }

    fn parse_statement(&mut self) -> Result<Statement, SqlError> {
        if self.check_kw("SELECT") {
            Ok(Statement::Select(self.parse_select()?))
        } else if self.check_kw("INSERT") {
            Ok(Statement::Insert(self.parse_insert()?))
        } else if self.check_kw("UPDATE") {
            Ok(Statement::Update(self.parse_update()?))
        } else if self.check_kw("DELETE") {
            Ok(Statement::Delete(self.parse_delete()?))
        } else if self.check_kw("CREATE") {
            self.parse_create()
        } else if self.check_kw("DROP") {
            self.parse_drop()
        } else if self.check_kw("BEGIN") {
            self.parse_begin()
        } else if self.consume_kw("COMMIT") || self.consume_kw("END") {
            let _ = self.consume_kw("TRANSACTION");
            Ok(Statement::Commit)
        } else if self.consume_kw("ROLLBACK") {
            let _ = self.consume_kw("TRANSACTION");
            Ok(Statement::Rollback)
        } else if self.check_kw("PRAGMA") {
            Ok(Statement::Pragma(self.parse_pragma()?))
        } else if self.consume_kw("EXPLAIN") {
            self.expect_kw("QUERY")?;
            self.expect_kw("PLAN")?;
            Ok(Statement::ExplainQueryPlan(Box::new(self.parse_select()?)))
        } else {
            Err(self.err("expected SQL statement"))
        }
    }

    // ------------------------------------------------------------------
    // DDL: CREATE / DROP TABLE, INDEX, VIEW
    // ------------------------------------------------------------------

    fn parse_create(&mut self) -> Result<Statement, SqlError> {
        let create_start = self.current_span_start();
        self.expect_kw("CREATE")?;
        let temporary = self.consume_kw("TEMP") || self.consume_kw("TEMPORARY");
        let unique = self.consume_kw("UNIQUE");

        if self.consume_kw("TABLE") {
            if unique {
                return Err(self.err("unexpected UNIQUE before TABLE"));
            }
            self.parse_create_table_rest(temporary)
        } else if self.consume_kw("INDEX") {
            if temporary {
                return Err(self.err("unexpected TEMP before INDEX"));
            }
            self.parse_create_index_rest(unique)
        } else if self.consume_kw("VIEW") {
            if unique {
                return Err(self.err("unexpected UNIQUE before VIEW"));
            }
            self.parse_create_view_rest(temporary, create_start)
        } else {
            Err(self.err("expected TABLE, INDEX, or VIEW after CREATE"))
        }
    }

    fn parse_create_table_rest(&mut self, temporary: bool) -> Result<Statement, SqlError> {
        let if_not_exists = if self.consume_kw("IF") {
            self.expect_kw("NOT")?;
            self.expect_kw("EXISTS")?;
            true
        } else {
            false
        };
        let name = self.parse_object_name()?;
        self.expect(&TokenKind::LParen)?;

        let mut columns = Vec::new();
        let mut constraints = Vec::new();

        loop {
            if self.is_table_constraint_start() {
                constraints.push(self.parse_table_constraint()?);
            } else {
                columns.push(self.parse_column_def()?);
            }
            if !self.consume_if(&TokenKind::Comma) {
                break;
            }
            if matches!(self.peek(), TokenKind::RParen) {
                return Err(self.err("trailing comma in CREATE TABLE column list"));
            }
        }
        self.expect(&TokenKind::RParen)?;

        let without_rowid = if self.consume_kw("WITHOUT") {
            self.expect_kw("ROWID")?;
            true
        } else {
            false
        };
        // Ignore optional STRICT keyword after WITHOUT ROWID or ')'
        let _ = self.consume_kw("STRICT");

        Ok(Statement::CreateTable(CreateTableStmt {
            if_not_exists,
            temporary,
            name,
            columns,
            constraints,
            without_rowid,
        }))
    }

    fn is_table_constraint_start(&self) -> bool {
        self.check_kw("CONSTRAINT")
            || self.check_kw("PRIMARY")
            || self.check_kw("UNIQUE")
            || self.check_kw("CHECK")
            || self.check_kw("FOREIGN")
    }

    fn parse_column_def(&mut self) -> Result<ColumnDef, SqlError> {
        let name = self.parse_ident()?;
        let type_name = self.parse_optional_type_name()?;
        let mut constraints = Vec::new();

        while !matches!(self.peek(), TokenKind::Comma | TokenKind::RParen | TokenKind::Eof) {
            if self.consume_kw("CONSTRAINT") {
                let _ = self.parse_ident()?;
            }
            if self.consume_kw("PRIMARY") {
                self.expect_kw("KEY")?;
                let order = self.parse_optional_sort_order();
                // Skip optional ON CONFLICT clause
                self.skip_optional_conflict_clause()?;
                let autoincrement = self.consume_kw("AUTOINCREMENT");
                constraints.push(ColumnConstraint::PrimaryKey {
                    order,
                    autoincrement,
                });
            } else if self.consume_kw("NOT") {
                self.expect_kw("NULL")?;
                self.skip_optional_conflict_clause()?;
                constraints.push(ColumnConstraint::NotNull);
            } else if self.consume_kw("NULL") {
                // Explicit NULL constraint (no-op in SQLite)
            } else if self.consume_kw("UNIQUE") {
                self.skip_optional_conflict_clause()?;
                constraints.push(ColumnConstraint::Unique);
            } else if self.consume_kw("DEFAULT") {
                let expr = if self.consume_if(&TokenKind::LParen) {
                    let e = self.parse_expr()?;
                    self.expect(&TokenKind::RParen)?;
                    e
                } else {
                    self.parse_unary_expr()?
                };
                constraints.push(ColumnConstraint::Default(expr));
            } else if self.consume_kw("CHECK") {
                self.expect(&TokenKind::LParen)?;
                let expr = self.parse_expr()?;
                self.expect(&TokenKind::RParen)?;
                constraints.push(ColumnConstraint::Check(expr));
            } else if self.consume_kw("COLLATE") {
                let col = self.parse_ident()?;
                constraints.push(ColumnConstraint::Collate(col));
            } else if self.consume_kw("REFERENCES") {
                let table = self.parse_ident()?;
                let cols = if self.consume_if(&TokenKind::LParen) {
                    let list = self.parse_ident_list()?;
                    self.expect(&TokenKind::RParen)?;
                    list
                } else {
                    Vec::new()
                };
                self.skip_optional_fk_actions()?;
                constraints.push(ColumnConstraint::References {
                    table,
                    columns: cols,
                });
            } else {
                return Err(self.err("unexpected token in column definition"));
            }
        }

        Ok(ColumnDef {
            name,
            type_name,
            constraints,
        })
    }

    fn parse_optional_type_name(&mut self) -> Result<Option<String>, SqlError> {
        let mut parts = Vec::new();
        while let TokenKind::Ident(s) = self.peek().clone() {
            if is_column_constraint_keyword(&s) {
                break;
            }
            self.advance();
            parts.push(s);
        }
        if parts.is_empty() {
            return Ok(None);
        }
        let mut type_str = parts.join(" ");
        // Optional (len) or (precision, scale)
        if self.consume_if(&TokenKind::LParen) {
            let mut args = Vec::new();
            loop {
                let sign = if self.consume_if(&TokenKind::Minus) {
                    "-"
                } else if self.consume_if(&TokenKind::Plus) {
                    "+"
                } else {
                    ""
                };
                match self.advance() {
                    TokenKind::Integer(n) => args.push(format!("{sign}{n}")),
                    TokenKind::Float(f) => args.push(format!("{sign}{f}")),
                    _ => return Err(self.err("expected numeric length in type name")),
                }
                if !self.consume_if(&TokenKind::Comma) {
                    break;
                }
            }
            self.expect(&TokenKind::RParen)?;
            type_str.push('(');
            type_str.push_str(&args.join(", "));
            type_str.push(')');
        }
        Ok(Some(type_str))
    }

    fn parse_table_constraint(&mut self) -> Result<TableConstraint, SqlError> {
        if self.consume_kw("CONSTRAINT") {
            let _ = self.parse_ident()?;
        }
        if self.consume_kw("PRIMARY") {
            self.expect_kw("KEY")?;
            self.expect(&TokenKind::LParen)?;
            let cols = self.parse_indexed_col_names()?;
            self.expect(&TokenKind::RParen)?;
            self.skip_optional_conflict_clause()?;
            Ok(TableConstraint::PrimaryKey(cols))
        } else if self.consume_kw("UNIQUE") {
            self.expect(&TokenKind::LParen)?;
            let cols = self.parse_indexed_col_names()?;
            self.expect(&TokenKind::RParen)?;
            self.skip_optional_conflict_clause()?;
            Ok(TableConstraint::Unique(cols))
        } else if self.consume_kw("CHECK") {
            self.expect(&TokenKind::LParen)?;
            let expr = self.parse_expr()?;
            self.expect(&TokenKind::RParen)?;
            Ok(TableConstraint::Check(expr))
        } else if self.consume_kw("FOREIGN") {
            self.expect_kw("KEY")?;
            self.expect(&TokenKind::LParen)?;
            let columns = self.parse_ident_list()?;
            self.expect(&TokenKind::RParen)?;
            self.expect_kw("REFERENCES")?;
            let ref_table = self.parse_ident()?;
            let ref_columns = if self.consume_if(&TokenKind::LParen) {
                let list = self.parse_ident_list()?;
                self.expect(&TokenKind::RParen)?;
                list
            } else {
                Vec::new()
            };
            self.skip_optional_fk_actions()?;
            Ok(TableConstraint::ForeignKey {
                columns,
                ref_table,
                ref_columns,
            })
        } else {
            Err(self.err("expected table constraint"))
        }
    }

    fn skip_optional_conflict_clause(&mut self) -> Result<(), SqlError> {
        if self.consume_kw("ON") {
            self.expect_kw("CONFLICT")?;
            let _ = self.parse_conflict_action()?;
        }
        Ok(())
    }

    fn skip_optional_fk_actions(&mut self) -> Result<(), SqlError> {
        while self.consume_kw("ON") {
            if !(self.consume_kw("DELETE") || self.consume_kw("UPDATE")) {
                return Err(self.err("expected DELETE or UPDATE after ON in foreign key"));
            }
            if self.consume_kw("SET") {
                if !(self.consume_kw("NULL") || self.consume_kw("DEFAULT")) {
                    return Err(self.err("expected NULL or DEFAULT after SET"));
                }
            } else if self.consume_kw("NO") {
                self.expect_kw("ACTION")?;
            } else if !(self.consume_kw("CASCADE") || self.consume_kw("RESTRICT")) {
                return Err(self.err("expected foreign key action"));
            }
        }
        Ok(())
    }

    fn parse_indexed_col_names(&mut self) -> Result<Vec<String>, SqlError> {
        let mut cols = Vec::new();
        loop {
            cols.push(self.parse_ident()?);
            if self.consume_kw("COLLATE") {
                let _ = self.parse_ident()?;
            }
            let _ = self.parse_optional_sort_order();
            if !self.consume_if(&TokenKind::Comma) {
                break;
            }
        }
        Ok(cols)
    }

    fn parse_ident_list(&mut self) -> Result<Vec<String>, SqlError> {
        let mut cols = Vec::new();
        loop {
            cols.push(self.parse_ident()?);
            if !self.consume_if(&TokenKind::Comma) {
                break;
            }
        }
        Ok(cols)
    }

    fn parse_create_index_rest(&mut self, unique: bool) -> Result<Statement, SqlError> {
        let if_not_exists = if self.consume_kw("IF") {
            self.expect_kw("NOT")?;
            self.expect_kw("EXISTS")?;
            true
        } else {
            false
        };
        let name = self.parse_object_name()?;
        self.expect_kw("ON")?;
        let table = self.parse_ident()?;
        self.expect(&TokenKind::LParen)?;
        let mut columns = Vec::new();
        loop {
            let expr = self.parse_expr()?;
            let collate = if self.consume_kw("COLLATE") {
                Some(self.parse_ident()?)
            } else {
                None
            };
            let order = self.parse_optional_sort_order();
            columns.push(IndexedColumn {
                expr,
                collate,
                order,
            });
            if !self.consume_if(&TokenKind::Comma) {
                break;
            }
        }
        self.expect(&TokenKind::RParen)?;
        let where_clause = if self.consume_kw("WHERE") {
            Some(self.parse_expr()?)
        } else {
            None
        };
        Ok(Statement::CreateIndex(CreateIndexStmt {
            unique,
            if_not_exists,
            name,
            table,
            columns,
            where_clause,
        }))
    }

    fn parse_create_view_rest(
        &mut self,
        temporary: bool,
        create_start: usize,
    ) -> Result<Statement, SqlError> {
        let if_not_exists = if self.consume_kw("IF") {
            self.expect_kw("NOT")?;
            self.expect_kw("EXISTS")?;
            true
        } else {
            false
        };
        let name = self.parse_object_name()?;
        let columns = if self.consume_if(&TokenKind::LParen) {
            let list = self.parse_ident_list()?;
            self.expect(&TokenKind::RParen)?;
            list
        } else {
            Vec::new()
        };
        self.expect_kw("AS")?;
        let query = self.parse_select()?;
        let end = self.prev_span_end().min(self.input.len());
        let raw_sql = self.input[create_start.min(end)..end].trim().to_string();
        Ok(Statement::CreateView(CreateViewStmt {
            temporary,
            if_not_exists,
            name,
            columns,
            query,
            raw_sql,
        }))
    }

    fn parse_drop(&mut self) -> Result<Statement, SqlError> {
        self.expect_kw("DROP")?;
        if self.consume_kw("TABLE") {
            let if_exists = self.parse_if_exists()?;
            let name = self.parse_object_name()?;
            Ok(Statement::DropTable(DropTableStmt { if_exists, name }))
        } else if self.consume_kw("INDEX") {
            let if_exists = self.parse_if_exists()?;
            let name = self.parse_object_name()?;
            Ok(Statement::DropIndex(DropIndexStmt { if_exists, name }))
        } else if self.consume_kw("VIEW") {
            let if_exists = self.parse_if_exists()?;
            let name = self.parse_object_name()?;
            Ok(Statement::DropView(DropViewStmt { if_exists, name }))
        } else {
            Err(self.err("expected TABLE, INDEX, or VIEW after DROP"))
        }
    }

    fn parse_if_exists(&mut self) -> Result<bool, SqlError> {
        if self.consume_kw("IF") {
            self.expect_kw("EXISTS")?;
            Ok(true)
        } else {
            Ok(false)
        }
    }

    // ------------------------------------------------------------------
    // Transactions & PRAGMA
    // ------------------------------------------------------------------

    fn parse_begin(&mut self) -> Result<Statement, SqlError> {
        self.expect_kw("BEGIN")?;
        let kind = if self.consume_kw("DEFERRED") {
            Some(BeginKind::Deferred)
        } else if self.consume_kw("IMMEDIATE") {
            Some(BeginKind::Immediate)
        } else if self.consume_kw("EXCLUSIVE") {
            Some(BeginKind::Exclusive)
        } else {
            None
        };
        let _ = self.consume_kw("TRANSACTION");
        Ok(Statement::Begin(BeginStmt { kind }))
    }

    fn parse_pragma(&mut self) -> Result<PragmaStmt, SqlError> {
        self.expect_kw("PRAGMA")?;
        let name = self.parse_object_name()?;
        let value = if self.consume_if(&TokenKind::Eq) {
            Some(self.parse_pragma_value()?)
        } else if self.consume_if(&TokenKind::LParen) {
            let v = self.parse_pragma_value()?;
            self.expect(&TokenKind::RParen)?;
            Some(v)
        } else {
            None
        };
        Ok(PragmaStmt { name, value })
    }

    fn parse_pragma_value(&mut self) -> Result<PragmaValue, SqlError> {
        let neg = self.consume_if(&TokenKind::Minus);
        if !neg {
            let _ = self.consume_if(&TokenKind::Plus);
        }
        match self.advance() {
            TokenKind::Integer(i) => Ok(PragmaValue::Integer(if neg {
                i.wrapping_neg()
            } else {
                i
            })),
            TokenKind::Float(f) => Ok(PragmaValue::Float(if neg { -f } else { f })),
            TokenKind::String(s) if !neg => Ok(PragmaValue::String(s)),
            TokenKind::Ident(s) | TokenKind::QuotedIdent(s) if !neg => Ok(PragmaValue::Ident(s)),
            _ => Err(self.err("expected PRAGMA value")),
        }
    }

    // ------------------------------------------------------------------
    // DML: INSERT, SELECT, UPDATE, DELETE
    // ------------------------------------------------------------------

    fn parse_conflict_action(&mut self) -> Result<ConflictAction, SqlError> {
        if self.consume_kw("ROLLBACK") {
            Ok(ConflictAction::Rollback)
        } else if self.consume_kw("ABORT") {
            Ok(ConflictAction::Abort)
        } else if self.consume_kw("FAIL") {
            Ok(ConflictAction::Fail)
        } else if self.consume_kw("IGNORE") {
            Ok(ConflictAction::Ignore)
        } else if self.consume_kw("REPLACE") {
            Ok(ConflictAction::Replace)
        } else {
            Err(self.err("expected conflict action (ROLLBACK|ABORT|FAIL|IGNORE|REPLACE)"))
        }
    }

    fn parse_insert(&mut self) -> Result<InsertStmt, SqlError> {
        self.expect_kw("INSERT")?;
        let or_action = if self.consume_kw("OR") {
            Some(self.parse_conflict_action()?)
        } else {
            None
        };
        self.expect_kw("INTO")?;
        let table = self.parse_object_name()?;
        let columns = if self.consume_if(&TokenKind::LParen) {
            let list = self.parse_ident_list()?;
            self.expect(&TokenKind::RParen)?;
            list
        } else {
            Vec::new()
        };

        let source = if self.consume_kw("VALUES") {
            let mut rows = Vec::new();
            loop {
                self.expect(&TokenKind::LParen)?;
                let mut row = Vec::new();
                loop {
                    row.push(self.parse_expr()?);
                    if !self.consume_if(&TokenKind::Comma) {
                        break;
                    }
                }
                self.expect(&TokenKind::RParen)?;
                rows.push(row);
                if !self.consume_if(&TokenKind::Comma) {
                    break;
                }
            }
            InsertSource::Values(rows)
        } else if self.check_kw("SELECT") {
            InsertSource::Select(Box::new(self.parse_select()?))
        } else if self.consume_kw("DEFAULT") {
            self.expect_kw("VALUES")?;
            InsertSource::DefaultValues
        } else {
            return Err(self.err("expected VALUES, SELECT, or DEFAULT VALUES in INSERT"));
        };

        Ok(InsertStmt {
            or_action,
            table,
            columns,
            source,
        })
    }

    fn parse_select(&mut self) -> Result<SelectStmt, SqlError> {
        self.enter_depth()?;
        let res = self.parse_select_inner();
        self.leave_depth();
        res
    }

    fn parse_select_inner(&mut self) -> Result<SelectStmt, SqlError> {
        let mut stmt = self.parse_select_core()?;

        let mut compound = Vec::new();
        loop {
            let op = if self.consume_kw("UNION") {
                if self.consume_kw("ALL") {
                    CompoundOp::UnionAll
                } else {
                    CompoundOp::Union
                }
            } else if self.consume_kw("INTERSECT") {
                CompoundOp::Intersect
            } else if self.consume_kw("EXCEPT") {
                CompoundOp::Except
            } else {
                break;
            };
            let right = self.parse_select_core()?;
            compound.push(CompoundSelect {
                op,
                select: Box::new(right),
            });
        }
        stmt.compound = compound;

        let mut order_by = Vec::new();
        if self.consume_kw("ORDER") {
            self.expect_kw("BY")?;
            loop {
                let expr = self.parse_expr()?;
                let order = self.parse_optional_sort_order();
                let nulls = if self.consume_kw("NULLS") {
                    if self.consume_kw("FIRST") {
                        Some(NullsOrder::First)
                    } else if self.consume_kw("LAST") {
                        Some(NullsOrder::Last)
                    } else {
                        return Err(self.err("expected FIRST or LAST after NULLS"));
                    }
                } else {
                    None
                };
                order_by.push(OrderByItem { expr, order, nulls });
                if !self.consume_if(&TokenKind::Comma) {
                    break;
                }
            }
        }
        stmt.order_by = order_by;

        let (limit, offset) = if self.consume_kw("LIMIT") {
            let first = self.parse_expr()?;
            if self.consume_kw("OFFSET") {
                let off = self.parse_expr()?;
                (Some(first), Some(off))
            } else if self.consume_if(&TokenKind::Comma) {
                // SQLite `LIMIT offset, count` syntax
                let count = self.parse_expr()?;
                (Some(count), Some(first))
            } else {
                (Some(first), None)
            }
        } else {
            (None, None)
        };
        stmt.limit = limit;
        stmt.offset = offset;

        Ok(stmt)
    }

    fn parse_select_core(&mut self) -> Result<SelectStmt, SqlError> {
        self.expect_kw("SELECT")?;
        let distinct = if self.consume_kw("DISTINCT") {
            true
        } else {
            let _ = self.consume_kw("ALL");
            false
        };

        let mut columns = Vec::new();
        loop {
            columns.push(self.parse_select_item()?);
            if !self.consume_if(&TokenKind::Comma) {
                break;
            }
        }

        let (from, joins) = if self.consume_kw("FROM") {
            let base = self.parse_table_ref()?;
            let mut joins = Vec::new();
            loop {
                if self.consume_if(&TokenKind::Comma) {
                    let table = self.parse_table_ref()?;
                    joins.push(JoinClause {
                        kind: JoinKind::Cross,
                        table,
                        constraint: None,
                    });
                } else if let Some(kind) = self.try_parse_join_kind()? {
                    let table = self.parse_table_ref()?;
                    let constraint = if self.consume_kw("ON") {
                        Some(JoinConstraint::On(self.parse_expr()?))
                    } else if self.consume_kw("USING") {
                        self.expect(&TokenKind::LParen)?;
                        let cols = self.parse_ident_list()?;
                        self.expect(&TokenKind::RParen)?;
                        Some(JoinConstraint::Using(cols))
                    } else {
                        None
                    };
                    joins.push(JoinClause {
                        kind,
                        table,
                        constraint,
                    });
                } else {
                    break;
                }
            }
            (Some(base), joins)
        } else {
            (None, Vec::new())
        };

        let where_clause = if self.consume_kw("WHERE") {
            Some(self.parse_expr()?)
        } else {
            None
        };

        let mut group_by = Vec::new();
        if self.consume_kw("GROUP") {
            self.expect_kw("BY")?;
            loop {
                group_by.push(self.parse_expr()?);
                if !self.consume_if(&TokenKind::Comma) {
                    break;
                }
            }
        }

        let having = if self.consume_kw("HAVING") {
            Some(self.parse_expr()?)
        } else {
            None
        };

        Ok(SelectStmt {
            distinct,
            columns,
            from,
            joins,
            where_clause,
            group_by,
            having,
            compound: Vec::new(),
            order_by: Vec::new(),
            limit: None,
            offset: None,
        })
    }

    fn parse_select_item(&mut self) -> Result<SelectItem, SqlError> {
        if self.consume_if(&TokenKind::Star) {
            return Ok(SelectItem::Wildcard);
        }
        if matches!(
            (self.peek(), self.peek_offset(1), self.peek_offset(2)),
            (
                TokenKind::Ident(_) | TokenKind::QuotedIdent(_),
                TokenKind::Dot,
                TokenKind::Star
            )
        ) {
            let table = self.parse_ident()?;
            self.advance(); // '.'
            self.advance(); // '*'
            return Ok(SelectItem::QualifiedWildcard(table));
        }

        let expr = self.parse_expr()?;
        let alias = if self.consume_kw("AS") || self.is_implicit_alias_start() {
            Some(self.parse_alias_name()?)
        } else {
            None
        };
        Ok(SelectItem::Expr { expr, alias })
    }

    fn parse_alias_name(&mut self) -> Result<String, SqlError> {
        match self.peek().clone() {
            TokenKind::Ident(s) | TokenKind::QuotedIdent(s) | TokenKind::String(s) => {
                self.advance();
                Ok(s)
            }
            _ => Err(self.err("expected alias name")),
        }
    }

    fn is_implicit_alias_start(&self) -> bool {
        match self.peek() {
            TokenKind::QuotedIdent(_) => true,
            TokenKind::Ident(s) => !is_clause_boundary_keyword(s),
            _ => false,
        }
    }

    fn parse_table_ref(&mut self) -> Result<TableRef, SqlError> {
        if self.consume_if(&TokenKind::LParen) {
            let query = Box::new(self.parse_select()?);
            self.expect(&TokenKind::RParen)?;
            let alias = self.parse_optional_table_alias()?;
            Ok(TableRef::Subquery { query, alias })
        } else {
            let name = self.parse_object_name()?;
            let alias = self.parse_optional_table_alias()?;
            Ok(TableRef::Table { name, alias })
        }
    }

    fn parse_optional_table_alias(&mut self) -> Result<Option<String>, SqlError> {
        if self.consume_kw("AS") || self.is_implicit_alias_start() {
            Ok(Some(self.parse_ident()?))
        } else {
            Ok(None)
        }
    }

    fn try_parse_join_kind(&mut self) -> Result<Option<JoinKind>, SqlError> {
        let natural = self.consume_kw("NATURAL");
        if self.consume_kw("LEFT") {
            let _ = self.consume_kw("OUTER");
            self.expect_kw("JOIN")?;
            Ok(Some(if natural {
                JoinKind::NaturalLeft
            } else {
                JoinKind::Left
            }))
        } else if self.consume_kw("INNER") {
            self.expect_kw("JOIN")?;
            Ok(Some(if natural {
                JoinKind::NaturalInner
            } else {
                JoinKind::Inner
            }))
        } else if self.consume_kw("CROSS") {
            if natural {
                return Err(self.err("NATURAL CROSS JOIN is not permitted"));
            }
            self.expect_kw("JOIN")?;
            Ok(Some(JoinKind::Cross))
        } else if self.consume_kw("JOIN") {
            Ok(Some(if natural {
                JoinKind::NaturalInner
            } else {
                JoinKind::Inner
            }))
        } else if natural {
            Err(self.err("expected JOIN after NATURAL"))
        } else {
            Ok(None)
        }
    }

    fn parse_optional_sort_order(&mut self) -> Option<SortOrder> {
        if self.consume_kw("ASC") {
            Some(SortOrder::Asc)
        } else if self.consume_kw("DESC") {
            Some(SortOrder::Desc)
        } else {
            None
        }
    }

    fn parse_update(&mut self) -> Result<UpdateStmt, SqlError> {
        self.expect_kw("UPDATE")?;
        let or_action = if self.consume_kw("OR") {
            Some(self.parse_conflict_action()?)
        } else {
            None
        };
        let table = self.parse_object_name()?;
        self.expect_kw("SET")?;
        let mut assignments = Vec::new();
        loop {
            let column = self.parse_ident()?;
            self.expect(&TokenKind::Eq)?;
            let value = self.parse_expr()?;
            assignments.push(Assignment { column, value });
            if !self.consume_if(&TokenKind::Comma) {
                break;
            }
        }
        let where_clause = if self.consume_kw("WHERE") {
            Some(self.parse_expr()?)
        } else {
            None
        };
        Ok(UpdateStmt {
            or_action,
            table,
            assignments,
            where_clause,
        })
    }

    fn parse_delete(&mut self) -> Result<DeleteStmt, SqlError> {
        self.expect_kw("DELETE")?;
        self.expect_kw("FROM")?;
        let table = self.parse_object_name()?;
        let where_clause = if self.consume_kw("WHERE") {
            Some(self.parse_expr()?)
        } else {
            None
        };
        Ok(DeleteStmt {
            table,
            where_clause,
        })
    }

    // ------------------------------------------------------------------
    // Expressions (precedence climbing / recursive descent)
    // ------------------------------------------------------------------

    fn parse_expr(&mut self) -> Result<Expr, SqlError> {
        self.enter_depth()?;
        let res = self.parse_or_expr();
        self.leave_depth();
        res
    }

    fn parse_or_expr(&mut self) -> Result<Expr, SqlError> {
        let mut expr = self.parse_and_expr()?;
        while self.consume_kw("OR") {
            let right = self.parse_and_expr()?;
            expr = Expr::BinaryOp {
                left: Box::new(expr),
                op: BinaryOp::Or,
                right: Box::new(right),
            };
        }
        Ok(expr)
    }

    fn parse_and_expr(&mut self) -> Result<Expr, SqlError> {
        let mut expr = self.parse_not_expr()?;
        while self.consume_kw("AND") {
            let right = self.parse_not_expr()?;
            expr = Expr::BinaryOp {
                left: Box::new(expr),
                op: BinaryOp::And,
                right: Box::new(right),
            };
        }
        Ok(expr)
    }

    fn parse_not_expr(&mut self) -> Result<Expr, SqlError> {
        if self.consume_kw("NOT") {
            if self.consume_kw("EXISTS") {
                return self.parse_exists_rest(true);
            }
            self.enter_depth()?;
            let inner = self.parse_not_expr();
            self.leave_depth();
            Ok(Expr::UnaryOp {
                op: UnaryOp::Not,
                expr: Box::new(inner?),
            })
        } else {
            self.parse_eq_expr()
        }
    }

    fn parse_eq_expr(&mut self) -> Result<Expr, SqlError> {
        let mut expr = self.parse_cmp_expr()?;
        loop {
            if self.consume_if(&TokenKind::Eq) {
                let right = self.parse_cmp_expr()?;
                expr = Expr::BinaryOp {
                    left: Box::new(expr),
                    op: BinaryOp::Eq,
                    right: Box::new(right),
                };
            } else if self.consume_if(&TokenKind::Ne) {
                let right = self.parse_cmp_expr()?;
                expr = Expr::BinaryOp {
                    left: Box::new(expr),
                    op: BinaryOp::Ne,
                    right: Box::new(right),
                };
            } else if self.consume_kw("ISNULL") {
                expr = Expr::IsNull {
                    expr: Box::new(expr),
                    negated: false,
                };
            } else if self.consume_kw("NOTNULL") {
                expr = Expr::IsNull {
                    expr: Box::new(expr),
                    negated: true,
                };
            } else if self.consume_kw("IS") {
                let negated = self.consume_kw("NOT");
                if self.consume_kw("NULL") {
                    expr = Expr::IsNull {
                        expr: Box::new(expr),
                        negated,
                    };
                } else {
                    let right = self.parse_cmp_expr()?;
                    expr = Expr::BinaryOp {
                        left: Box::new(expr),
                        op: if negated {
                            BinaryOp::IsNot
                        } else {
                            BinaryOp::Is
                        },
                        right: Box::new(right),
                    };
                }
            } else if self.check_kw("NOT")
                && (self.check_kw_at(1, "IN")
                    || self.check_kw_at(1, "LIKE")
                    || self.check_kw_at(1, "GLOB")
                    || self.check_kw_at(1, "BETWEEN"))
            {
                self.advance(); // NOT
                expr = self.parse_predicate_rest(expr, true)?;
            } else if self.check_kw("IN")
                || self.check_kw("LIKE")
                || self.check_kw("GLOB")
                || self.check_kw("BETWEEN")
            {
                expr = self.parse_predicate_rest(expr, false)?;
            } else {
                break;
            }
        }
        Ok(expr)
    }

    fn parse_predicate_rest(&mut self, expr: Expr, negated: bool) -> Result<Expr, SqlError> {
        if self.consume_kw("BETWEEN") {
            let low = self.parse_cmp_expr()?;
            self.expect_kw("AND")?;
            let high = self.parse_cmp_expr()?;
            Ok(Expr::Between {
                expr: Box::new(expr),
                low: Box::new(low),
                high: Box::new(high),
                negated,
            })
        } else if self.consume_kw("IN") {
            self.expect(&TokenKind::LParen)?;
            if self.check_kw("SELECT") {
                let subquery = Box::new(self.parse_select()?);
                self.expect(&TokenKind::RParen)?;
                Ok(Expr::InSubquery {
                    expr: Box::new(expr),
                    subquery,
                    negated,
                })
            } else {
                let mut list = Vec::new();
                if !matches!(self.peek(), TokenKind::RParen) {
                    loop {
                        list.push(self.parse_expr()?);
                        if !self.consume_if(&TokenKind::Comma) {
                            break;
                        }
                    }
                }
                self.expect(&TokenKind::RParen)?;
                Ok(Expr::InList {
                    expr: Box::new(expr),
                    list,
                    negated,
                })
            }
        } else if self.consume_kw("LIKE") {
            let pattern = self.parse_cmp_expr()?;
            let escape = if self.consume_kw("ESCAPE") {
                Some(Box::new(self.parse_cmp_expr()?))
            } else {
                None
            };
            Ok(Expr::Like {
                expr: Box::new(expr),
                pattern: Box::new(pattern),
                escape,
                negated,
            })
        } else if self.consume_kw("GLOB") {
            let pattern = self.parse_cmp_expr()?;
            Ok(Expr::Glob {
                expr: Box::new(expr),
                pattern: Box::new(pattern),
                negated,
            })
        } else {
            Err(self.err("expected BETWEEN, IN, LIKE, or GLOB"))
        }
    }

    fn parse_cmp_expr(&mut self) -> Result<Expr, SqlError> {
        let mut expr = self.parse_bitwise_expr()?;
        loop {
            let op = match self.peek() {
                TokenKind::Lt => BinaryOp::Lt,
                TokenKind::Le => BinaryOp::Le,
                TokenKind::Gt => BinaryOp::Gt,
                TokenKind::Ge => BinaryOp::Ge,
                _ => break,
            };
            self.advance();
            let right = self.parse_bitwise_expr()?;
            expr = Expr::BinaryOp {
                left: Box::new(expr),
                op,
                right: Box::new(right),
            };
        }
        Ok(expr)
    }

    fn parse_bitwise_expr(&mut self) -> Result<Expr, SqlError> {
        let mut expr = self.parse_add_expr()?;
        loop {
            let op = match self.peek() {
                TokenKind::ShiftL => BinaryOp::ShiftL,
                TokenKind::ShiftR => BinaryOp::ShiftR,
                TokenKind::BitAnd => BinaryOp::BitAnd,
                TokenKind::BitOr => BinaryOp::BitOr,
                _ => break,
            };
            self.advance();
            let right = self.parse_add_expr()?;
            expr = Expr::BinaryOp {
                left: Box::new(expr),
                op,
                right: Box::new(right),
            };
        }
        Ok(expr)
    }

    fn parse_add_expr(&mut self) -> Result<Expr, SqlError> {
        let mut expr = self.parse_mul_expr()?;
        loop {
            let op = match self.peek() {
                TokenKind::Plus => BinaryOp::Add,
                TokenKind::Minus => BinaryOp::Sub,
                _ => break,
            };
            self.advance();
            let right = self.parse_mul_expr()?;
            expr = Expr::BinaryOp {
                left: Box::new(expr),
                op,
                right: Box::new(right),
            };
        }
        Ok(expr)
    }

    fn parse_mul_expr(&mut self) -> Result<Expr, SqlError> {
        let mut expr = self.parse_concat_expr()?;
        loop {
            let op = match self.peek() {
                TokenKind::Star => BinaryOp::Mul,
                TokenKind::Slash => BinaryOp::Div,
                TokenKind::Percent => BinaryOp::Mod,
                _ => break,
            };
            self.advance();
            let right = self.parse_concat_expr()?;
            expr = Expr::BinaryOp {
                left: Box::new(expr),
                op,
                right: Box::new(right),
            };
        }
        Ok(expr)
    }

    fn parse_concat_expr(&mut self) -> Result<Expr, SqlError> {
        let mut expr = self.parse_collate_expr()?;
        while self.consume_if(&TokenKind::Concat) {
            let right = self.parse_collate_expr()?;
            expr = Expr::BinaryOp {
                left: Box::new(expr),
                op: BinaryOp::Concat,
                right: Box::new(right),
            };
        }
        Ok(expr)
    }

    fn parse_collate_expr(&mut self) -> Result<Expr, SqlError> {
        let mut expr = self.parse_unary_expr()?;
        while self.consume_kw("COLLATE") {
            let collation = self.parse_ident()?;
            expr = Expr::Collate {
                expr: Box::new(expr),
                collation,
            };
        }
        Ok(expr)
    }

    fn parse_unary_expr(&mut self) -> Result<Expr, SqlError> {
        let op = match self.peek() {
            TokenKind::Plus => Some(UnaryOp::Plus),
            TokenKind::Minus => Some(UnaryOp::Minus),
            TokenKind::BitNot => Some(UnaryOp::BitNot),
            _ => None,
        };
        if let Some(op) = op {
            self.advance();
            self.enter_depth()?;
            let inner = self.parse_unary_expr();
            self.leave_depth();
            Ok(Expr::UnaryOp {
                op,
                expr: Box::new(inner?),
            })
        } else {
            self.parse_primary_expr()
        }
    }

    fn parse_primary_expr(&mut self) -> Result<Expr, SqlError> {
        match self.peek().clone() {
            TokenKind::Integer(i) => {
                self.advance();
                Ok(Expr::Literal(Value::Integer(i)))
            }
            TokenKind::Float(f) => {
                self.advance();
                Ok(Expr::Literal(Value::from_f64(f)))
            }
            TokenKind::String(s) => {
                self.advance();
                Ok(Expr::Literal(Value::Text(s)))
            }
            TokenKind::Blob(b) => {
                self.advance();
                Ok(Expr::Literal(Value::Blob(b)))
            }
            TokenKind::Param(p) => {
                self.advance();
                Ok(Expr::Param(p))
            }
            TokenKind::LParen => {
                self.advance();
                if self.check_kw("SELECT") {
                    let query = Box::new(self.parse_select()?);
                    self.expect(&TokenKind::RParen)?;
                    Ok(Expr::Subquery(query))
                } else {
                    let inner = self.parse_expr()?;
                    self.expect(&TokenKind::RParen)?;
                    Ok(Expr::Parenthesized(Box::new(inner)))
                }
            }
            TokenKind::Ident(ref kw) if kw.eq_ignore_ascii_case("NULL") => {
                self.advance();
                Ok(Expr::Literal(Value::Null))
            }
            TokenKind::Ident(ref kw) if kw.eq_ignore_ascii_case("TRUE") => {
                self.advance();
                Ok(Expr::Literal(Value::Integer(1)))
            }
            TokenKind::Ident(ref kw) if kw.eq_ignore_ascii_case("FALSE") => {
                self.advance();
                Ok(Expr::Literal(Value::Integer(0)))
            }
            TokenKind::Ident(ref kw) if kw.eq_ignore_ascii_case("CASE") => self.parse_case_expr(),
            TokenKind::Ident(ref kw) if kw.eq_ignore_ascii_case("CAST") => self.parse_cast_expr(),
            TokenKind::Ident(ref kw) if kw.eq_ignore_ascii_case("EXISTS") => {
                self.advance();
                self.parse_exists_rest(false)
            }
            TokenKind::Ident(name) | TokenKind::QuotedIdent(name) => {
                let was_unquoted = matches!(self.peek(), TokenKind::Ident(_));
                self.advance();
                // Function call: name(...)
                if was_unquoted && self.consume_if(&TokenKind::LParen) {
                    let (args, distinct) = if self.consume_if(&TokenKind::Star) {
                        (FunctionArgs::Wildcard, false)
                    } else if matches!(self.peek(), TokenKind::RParen) {
                        (FunctionArgs::Exprs(Vec::new()), false)
                    } else {
                        let distinct = self.consume_kw("DISTINCT");
                        let mut list = Vec::new();
                        loop {
                            list.push(self.parse_expr()?);
                            if !self.consume_if(&TokenKind::Comma) {
                                break;
                            }
                        }
                        (FunctionArgs::Exprs(list), distinct)
                    };
                    self.expect(&TokenKind::RParen)?;
                    Ok(Expr::FunctionCall {
                        name,
                        args,
                        distinct,
                    })
                } else if self.consume_if(&TokenKind::Dot) {
                    let column = self.parse_ident()?;
                    Ok(Expr::ColumnRef {
                        table: Some(name),
                        column,
                    })
                } else {
                    Ok(Expr::ColumnRef {
                        table: None,
                        column: name,
                    })
                }
            }
            _ => Err(self.err("expected expression")),
        }
    }

    fn parse_case_expr(&mut self) -> Result<Expr, SqlError> {
        self.expect_kw("CASE")?;
        let operand = if !self.check_kw("WHEN") {
            Some(Box::new(self.parse_expr()?))
        } else {
            None
        };
        let mut when_clauses = Vec::new();
        while self.consume_kw("WHEN") {
            let cond = self.parse_expr()?;
            self.expect_kw("THEN")?;
            let result = self.parse_expr()?;
            when_clauses.push((cond, result));
        }
        if when_clauses.is_empty() {
            return Err(self.err("CASE expression requires at least one WHEN clause"));
        }
        let else_clause = if self.consume_kw("ELSE") {
            Some(Box::new(self.parse_expr()?))
        } else {
            None
        };
        self.expect_kw("END")?;
        Ok(Expr::Case {
            operand,
            when_clauses,
            else_clause,
        })
    }

    fn parse_cast_expr(&mut self) -> Result<Expr, SqlError> {
        self.expect_kw("CAST")?;
        self.expect(&TokenKind::LParen)?;
        let expr = self.parse_expr()?;
        self.expect_kw("AS")?;
        let type_name = self
            .parse_optional_type_name()?
            .ok_or_else(|| self.err("expected type name in CAST"))?;
        self.expect(&TokenKind::RParen)?;
        Ok(Expr::Cast {
            expr: Box::new(expr),
            type_name,
        })
    }

    fn parse_exists_rest(&mut self, negated: bool) -> Result<Expr, SqlError> {
        self.expect(&TokenKind::LParen)?;
        let subquery = Box::new(self.parse_select()?);
        self.expect(&TokenKind::RParen)?;
        Ok(Expr::Exists { subquery, negated })
    }
}

fn is_column_constraint_keyword(s: &str) -> bool {
    s.eq_ignore_ascii_case("CONSTRAINT")
        || s.eq_ignore_ascii_case("PRIMARY")
        || s.eq_ignore_ascii_case("NOT")
        || s.eq_ignore_ascii_case("NULL")
        || s.eq_ignore_ascii_case("UNIQUE")
        || s.eq_ignore_ascii_case("DEFAULT")
        || s.eq_ignore_ascii_case("CHECK")
        || s.eq_ignore_ascii_case("COLLATE")
        || s.eq_ignore_ascii_case("REFERENCES")
        || s.eq_ignore_ascii_case("GENERATED")
        || s.eq_ignore_ascii_case("AS")
}

fn is_clause_boundary_keyword(s: &str) -> bool {
    s.eq_ignore_ascii_case("FROM")
        || s.eq_ignore_ascii_case("WHERE")
        || s.eq_ignore_ascii_case("GROUP")
        || s.eq_ignore_ascii_case("HAVING")
        || s.eq_ignore_ascii_case("ORDER")
        || s.eq_ignore_ascii_case("LIMIT")
        || s.eq_ignore_ascii_case("OFFSET")
        || s.eq_ignore_ascii_case("JOIN")
        || s.eq_ignore_ascii_case("INNER")
        || s.eq_ignore_ascii_case("LEFT")
        || s.eq_ignore_ascii_case("RIGHT")
        || s.eq_ignore_ascii_case("CROSS")
        || s.eq_ignore_ascii_case("NATURAL")
        || s.eq_ignore_ascii_case("ON")
        || s.eq_ignore_ascii_case("USING")
        || s.eq_ignore_ascii_case("UNION")
        || s.eq_ignore_ascii_case("EXCEPT")
        || s.eq_ignore_ascii_case("INTERSECT")
        || s.eq_ignore_ascii_case("SET")
        || s.eq_ignore_ascii_case("VALUES")
}
