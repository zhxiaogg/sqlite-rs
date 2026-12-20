//! Schema name resolution, column/`rowid` binding, type-affinity metadata,
//! wildcard expansion, secondary index binding, multi-table join scoping,
//! subquery binding, and expression validation for `vsqlite-sql`.

use std::collections::HashSet;

use crate::ast::{
    BeginStmt, BinaryOp, ColumnConstraint, ConflictAction, CreateIndexStmt, CreateTableStmt,
    DeleteStmt, DropIndexStmt, DropTableStmt, Expr, FunctionArgs, InsertSource, InsertStmt,
    JoinClause, JoinConstraint, JoinKind, NullsOrder, OrderByItem, PragmaStmt, SelectItem,
    SelectStmt, SortOrder, Statement, TableRef, UnaryOp, UpdateStmt,
};
use crate::catalog::{Catalog, IndexSchema, SchemaColumn, SchemaObjectKind, TableSchema};
use crate::value::{Affinity, Value};
use crate::SqlError;

/// Resolved target of a column reference within a bound row.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ColumnTarget {
    /// Physical column slot in the decoded row (0-based across joined tables).
    Slot(usize),
    /// Implicit B-tree `rowid` (or an `INTEGER PRIMARY KEY` column alias) for a single-table query.
    Rowid,
    /// Implicit B-tree `rowid` of the `n`-th table source in a multi-table join.
    TableRowid(usize),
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
    InSubquery {
        expr: Box<BoundExpr>,
        subquery: Box<BoundSelect>,
        negated: bool,
    },
    ScalarSubquery(Box<BoundSelect>),
    Exists {
        subquery: Box<BoundSelect>,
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

/// A single indexed column inside a [`BoundIndex`].
#[derive(Debug, Clone, PartialEq)]
pub struct BoundIndexColumn {
    /// Physical column index in `BoundTable.columns`, or `None` if indexing `rowid` directly.
    pub col_index: Option<usize>,
    pub name: String,
    pub affinity: Affinity,
}

/// Bound secondary index metadata attached to a [`BoundTable`].
#[derive(Debug, Clone, PartialEq)]
pub struct BoundIndex {
    pub name: String,
    pub table_name: String,
    pub rootpage: u32,
    pub unique: bool,
    pub columns: Vec<BoundIndexColumn>,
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
    /// Secondary indexes defined on this table.
    pub indexes: Vec<BoundIndex>,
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

/// A single bound table or derived-table source in a `FROM` or `JOIN` clause.
#[derive(Debug, Clone, PartialEq)]
pub enum BoundTableSource {
    Table(BoundTable),
    Subquery {
        query: Box<BoundSelect>,
        alias: String,
        columns: Vec<String>,
    },
}

impl BoundTableSource {
    pub fn col_count(&self) -> usize {
        match self {
            BoundTableSource::Table(t) => t.columns.len(),
            BoundTableSource::Subquery { columns, .. } => columns.len(),
        }
    }

    pub fn alias(&self) -> &str {
        match self {
            BoundTableSource::Table(t) => &t.alias,
            BoundTableSource::Subquery { alias, .. } => alias,
        }
    }
}

/// A bound `JOIN` clause attached to a [`BoundFrom`].
#[derive(Debug, Clone, PartialEq)]
pub struct BoundJoin {
    pub kind: JoinKind,
    pub source: BoundTableSource,
    pub on: Option<BoundExpr>,
}

/// Bound `FROM` clause consisting of a base source and zero or more `JOIN`s.
#[derive(Debug, Clone, PartialEq)]
pub struct BoundFrom {
    pub base: BoundTableSource,
    pub joins: Vec<BoundJoin>,
}

impl BoundFrom {
    /// Returns the single base [`BoundTable`] iff there are no joins and the base
    /// source is a plain table.
    pub fn single_table(&self) -> Option<&BoundTable> {
        if self.joins.is_empty() {
            match &self.base {
                BoundTableSource::Table(t) => Some(t),
                BoundTableSource::Subquery { .. } => None,
            }
        } else {
            None
        }
    }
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
    pub from: Option<BoundFrom>,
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

/// Bound `DROP TABLE` statement (including associated secondary indexes to cascade-drop).
#[derive(Debug, Clone, PartialEq)]
pub struct BoundDropTable {
    pub name: String,
    pub if_exists: bool,
    pub existing: Option<TableSchema>,
    pub schema_rowid: Option<i64>,
    /// `(schema_rowid, rootpage)` for each secondary index belonging to this table.
    pub associated_indexes: Vec<(i64, u32)>,
}

/// Bound `CREATE [UNIQUE] INDEX [IF NOT EXISTS]` statement.
#[derive(Debug, Clone, PartialEq)]
pub struct BoundCreateIndex {
    pub stmt: CreateIndexStmt,
    pub table: Option<BoundTable>,
    pub columns: Vec<BoundIndexColumn>,
    pub already_exists: bool,
}

/// Bound `DROP INDEX [IF EXISTS]` statement.
#[derive(Debug, Clone, PartialEq)]
pub struct BoundDropIndex {
    pub name: String,
    pub if_exists: bool,
    pub existing: Option<IndexSchema>,
    pub schema_rowid: Option<i64>,
}

/// Top-level bound statement ready for planning/execution.
#[derive(Debug, Clone, PartialEq)]
pub enum BoundStatement {
    Select(BoundSelect),
    ExplainQueryPlan(Box<BoundSelect>),
    Insert(BoundInsert),
    Update(BoundUpdate),
    Delete(BoundDelete),
    CreateTable(BoundCreateTable),
    DropTable(BoundDropTable),
    CreateIndex(BoundCreateIndex),
    DropIndex(BoundDropIndex),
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

/// Internal scope entry representing one table or derived table in `FROM`/`JOIN`.
#[derive(Debug, Clone)]
struct ScopeSource {
    table_name: String,
    alias: String,
    has_explicit_alias: bool,
    slot_offset: usize,
    columns: Vec<(String, bool)>,
    source_idx: usize,
    has_rowid: bool,
}

/// Multi-table column resolution scope.
#[derive(Debug, Clone, Default)]
struct BindScope {
    sources: Vec<ScopeSource>,
    total_slots: usize,
}

impl BindScope {
    fn from_single_table(tbl: &BoundTable) -> Self {
        let mut s = Self::default();
        s.push_table(tbl, !tbl.alias.eq_ignore_ascii_case(&tbl.name));
        s
    }

    fn push_source(&mut self, src: &BoundTableSource, has_explicit_alias: bool) {
        match src {
            BoundTableSource::Table(t) => self.push_table(t, has_explicit_alias),
            BoundTableSource::Subquery { alias, columns, .. } => {
                let source_idx = self.sources.len();
                let slot_offset = self.total_slots;
                let cols = columns.iter().map(|c| (c.clone(), false)).collect::<Vec<_>>();
                self.total_slots += cols.len();
                self.sources.push(ScopeSource {
                    table_name: alias.clone(),
                    alias: alias.clone(),
                    has_explicit_alias: true,
                    slot_offset,
                    columns: cols,
                    source_idx,
                    has_rowid: false,
                });
            }
        }
    }

    fn push_table(&mut self, tbl: &BoundTable, has_explicit_alias: bool) {
        let source_idx = self.sources.len();
        let slot_offset = self.total_slots;
        let cols = tbl
            .columns
            .iter()
            .map(|c| (c.name.clone(), c.is_integer_primary_key))
            .collect::<Vec<_>>();
        self.total_slots += cols.len();
        self.sources.push(ScopeSource {
            table_name: tbl.name.clone(),
            alias: tbl.alias.clone(),
            has_explicit_alias,
            slot_offset,
            columns: cols,
            source_idx,
            has_rowid: true,
        });
    }

    fn is_single_table(&self) -> bool {
        self.sources.len() == 1 && self.sources[0].has_rowid
    }

    fn matches_qualifier(src: &ScopeSource, qualifier: &str) -> bool {
        if src.alias.eq_ignore_ascii_case(qualifier) {
            return true;
        }
        if !src.has_explicit_alias && src.table_name.eq_ignore_ascii_case(qualifier) {
            return true;
        }
        false
    }

    fn resolve_in_source(&self, src: &ScopeSource, column: &str) -> Option<ColumnTarget> {
        let single = self.is_single_table();
        for (idx, (col_name, is_ipk)) in src.columns.iter().enumerate() {
            if col_name.eq_ignore_ascii_case(column) {
                if *is_ipk && single {
                    return Some(ColumnTarget::Rowid);
                }
                return Some(ColumnTarget::Slot(src.slot_offset + idx));
            }
        }
        if src.has_rowid && is_rowid_alias(column) {
            if single {
                return Some(ColumnTarget::Rowid);
            }
            return Some(ColumnTarget::TableRowid(src.source_idx));
        }
        None
    }

    fn resolve_column(
        &self,
        qualifier: Option<&str>,
        column: &str,
    ) -> Result<ColumnTarget, SqlError> {
        if self.sources.is_empty() {
            return Err(SqlError::Bind(format!("no such column: {column}")));
        }
        if let Some(q) = qualifier {
            let mut found: Option<ColumnTarget> = None;
            for src in &self.sources {
                if Self::matches_qualifier(src, q) {
                    if let Some(target) = self.resolve_in_source(src, column) {
                        if found.is_some() {
                            return Err(SqlError::Bind(format!(
                                "ambiguous column name: {q}.{column}"
                            )));
                        }
                        found = Some(target);
                    }
                }
            }
            found.ok_or_else(|| SqlError::Bind(format!("no such column: {q}.{column}")))
        } else {
            let mut found: Option<ColumnTarget> = None;
            for src in &self.sources {
                if let Some(target) = self.resolve_in_source(src, column) {
                    if found.is_some() {
                        return Err(SqlError::Bind(format!("ambiguous column name: {column}")));
                    }
                    found = Some(target);
                }
            }
            found.ok_or_else(|| SqlError::Bind(format!("no such column: {column}")))
        }
    }

    fn expand_all_wildcards(&self, out: &mut Vec<BoundProjection>) {
        let single = self.is_single_table();
        for src in &self.sources {
            for (idx, (col_name, is_ipk)) in src.columns.iter().enumerate() {
                let target = if *is_ipk && single {
                    ColumnTarget::Rowid
                } else {
                    ColumnTarget::Slot(src.slot_offset + idx)
                };
                out.push(BoundProjection {
                    name: col_name.clone(),
                    expr: BoundExpr::Column(target),
                });
            }
        }
    }

    fn expand_qualified_wildcard(
        &self,
        qualifier: &str,
        out: &mut Vec<BoundProjection>,
    ) -> Result<(), SqlError> {
        let single = self.is_single_table();
        let mut matched = false;
        for src in &self.sources {
            if Self::matches_qualifier(src, qualifier) {
                matched = true;
                for (idx, (col_name, is_ipk)) in src.columns.iter().enumerate() {
                    let target = if *is_ipk && single {
                        ColumnTarget::Rowid
                    } else {
                        ColumnTarget::Slot(src.slot_offset + idx)
                    };
                    out.push(BoundProjection {
                        name: col_name.clone(),
                        expr: BoundExpr::Column(target),
                    });
                }
            }
        }
        if !matched {
            return Err(SqlError::Bind(format!("no such table: {qualifier}")));
        }
        Ok(())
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
        Statement::ExplainQueryPlan(s) => {
            BoundStatement::ExplainQueryPlan(Box::new(bind_select(s, catalog, &mut params)?))
        }
        Statement::Insert(i) => BoundStatement::Insert(bind_insert(i, catalog, &mut params)?),
        Statement::Update(u) => BoundStatement::Update(bind_update(u, catalog, &mut params)?),
        Statement::Delete(d) => BoundStatement::Delete(bind_delete(d, catalog, &mut params)?),
        Statement::CreateTable(c) => BoundStatement::CreateTable(bind_create_table(c, catalog)?),
        Statement::DropTable(d) => BoundStatement::DropTable(bind_drop_table(d, catalog)?),
        Statement::CreateIndex(c) => BoundStatement::CreateIndex(bind_create_index(c, catalog)?),
        Statement::DropIndex(d) => BoundStatement::DropIndex(bind_drop_index(d, catalog)?),
        Statement::Begin(b) => BoundStatement::Begin(*b),
        Statement::Commit => BoundStatement::Commit,
        Statement::Rollback => BoundStatement::Rollback,
        Statement::Pragma(p) => BoundStatement::Pragma(p.clone()),
        other => {
            return Err(SqlError::Exec(format!(
                "statement type not yet supported: {other:?}"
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
            indexes: Vec::new(),
        });
    }

    let schema = catalog
        .table(name)
        .ok_or_else(|| SqlError::Bind(format!("no such table: {name}")))?;
    if schema.without_rowid {
        return Err(SqlError::Exec(format!(
            "WITHOUT ROWID table '{}' is not supported",
            schema.name
        )));
    }
    build_bound_table(schema, alias, catalog)
}

fn build_bound_table(
    schema: &TableSchema,
    alias: Option<&str>,
    catalog: &Catalog,
) -> Result<BoundTable, SqlError> {
    let mut columns = Vec::with_capacity(schema.columns.len());
    let mut ipk_index = None;
    let mut dummy_params = ParamBinder::default();
    let empty_scope = BindScope::default();

    for (idx, col) in schema.columns.iter().enumerate() {
        if col.is_integer_primary_key {
            ipk_index = Some(idx);
        }
        let default_expr = find_default_expr(schema, idx)
            .map(|e| bind_expr_in_scope(e, &empty_scope, catalog, &mut dummy_params))
            .transpose()?;
        columns.push(BoundColumn {
            name: col.name.clone(),
            affinity: col.affinity,
            is_integer_primary_key: col.is_integer_primary_key,
            not_null: col.not_null,
            default_expr,
        });
    }

    let mut indexes = Vec::new();
    for idx_schema in catalog.indexes_for_table(&schema.name) {
        if let Some(ref idx_ddl) = idx_schema.ddl {
            if idx_ddl.where_clause.is_some() {
                continue;
            }
            if let Ok(idx_cols) = resolve_index_columns(&columns, &idx_ddl.columns) {
                indexes.push(BoundIndex {
                    name: idx_schema.name.clone(),
                    table_name: schema.name.clone(),
                    rootpage: idx_schema.rootpage,
                    unique: idx_schema.unique,
                    columns: idx_cols,
                });
            }
        }
    }

    Ok(BoundTable {
        name: schema.name.clone(),
        alias: alias.unwrap_or(&schema.name).to_string(),
        rootpage: schema.rootpage,
        columns,
        ipk_index,
        indexes,
    })
}

fn resolve_index_columns(
    table_cols: &[BoundColumn],
    indexed_cols: &[crate::ast::IndexedColumn],
) -> Result<Vec<BoundIndexColumn>, SqlError> {
    if indexed_cols.is_empty() {
        return Err(SqlError::Bind(
            "CREATE INDEX must specify at least one column".into(),
        ));
    }
    let mut out = Vec::with_capacity(indexed_cols.len());
    for ic in indexed_cols {
        if let Some(SortOrder::Desc) = ic.order {
            return Err(SqlError::Exec(
                "DESC index column ordering is not yet supported".into(),
            ));
        }
        let col_name = extract_indexed_column_name(&ic.expr)?;
        if let Some((pos, col)) = table_cols
            .iter()
            .enumerate()
            .find(|(_, c)| c.name.eq_ignore_ascii_case(&col_name))
        {
            out.push(BoundIndexColumn {
                col_index: Some(pos),
                name: col.name.clone(),
                affinity: col.affinity,
            });
        } else if is_rowid_alias(&col_name) {
            out.push(BoundIndexColumn {
                col_index: None,
                name: col_name,
                affinity: Affinity::Integer,
            });
        } else {
            return Err(SqlError::Bind(format!(
                "no such column in index definition: {col_name}"
            )));
        }
    }
    Ok(out)
}

fn extract_indexed_column_name(expr: &Expr) -> Result<String, SqlError> {
    match expr {
        Expr::ColumnRef {
            table: None,
            column,
        } => Ok(column.clone()),
        Expr::Parenthesized(inner) => extract_indexed_column_name(inner),
        other => Err(SqlError::Exec(format!(
            "expression indexes are not yet supported: {other:?}"
        ))),
    }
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

fn bind_table_ref(
    tref: &TableRef,
    catalog: &Catalog,
    params: &mut ParamBinder,
) -> Result<(BoundTableSource, bool), SqlError> {
    match tref {
        TableRef::Table { name, alias } => {
            let tbl = resolve_bound_table(name, alias.as_deref(), catalog)?;
            Ok((BoundTableSource::Table(tbl), alias.is_some()))
        }
        TableRef::Subquery { query, alias } => {
            let bound = bind_select(query, catalog, params)?;
            let columns = bound.projections.iter().map(|p| p.name.clone()).collect();
            let effective_alias = alias.clone().unwrap_or_else(|| "__subquery__".into());
            Ok((
                BoundTableSource::Subquery {
                    query: Box::new(bound),
                    alias: effective_alias,
                    columns,
                },
                true,
            ))
        }
    }
}

fn bind_select(
    stmt: &SelectStmt,
    catalog: &Catalog,
    params: &mut ParamBinder,
) -> Result<BoundSelect, SqlError> {
    if !stmt.group_by.is_empty() || stmt.having.is_some() {
        return Err(SqlError::Exec(
            "GROUP BY / HAVING clauses are not yet supported".into(),
        ));
    }

    let mut scope = BindScope::default();
    let from = match &stmt.from {
        None => {
            if !stmt.joins.is_empty() {
                return Err(SqlError::Bind("JOIN requires a FROM table".into()));
            }
            None
        }
        Some(base_ref) => {
            let (base_src, base_explicit) = bind_table_ref(base_ref, catalog, params)?;
            scope.push_source(&base_src, base_explicit);

            let mut bound_joins = Vec::with_capacity(stmt.joins.len());
            for jc in &stmt.joins {
                bound_joins.push(bind_join_clause(jc, &mut scope, catalog, params)?);
            }
            Some(BoundFrom {
                base: base_src,
                joins: bound_joins,
            })
        }
    };

    let mut projections = Vec::new();
    for item in &stmt.columns {
        match item {
            SelectItem::Wildcard => {
                if scope.sources.is_empty() {
                    return Err(SqlError::Bind("no tables specified for SELECT *".into()));
                }
                scope.expand_all_wildcards(&mut projections);
            }
            SelectItem::QualifiedWildcard(qualifier) => {
                scope.expand_qualified_wildcard(qualifier, &mut projections)?;
            }
            SelectItem::Expr { expr, alias } => {
                let bound = bind_expr_in_scope(expr, &scope, catalog, params)?;
                let name = alias.clone().unwrap_or_else(|| default_expr_name(expr));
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
        .map(|e| bind_expr_in_scope(e, &scope, catalog, params))
        .transpose()?;

    let mut order_by = Vec::with_capacity(stmt.order_by.len());
    for item in &stmt.order_by {
        let bound_expr = bind_order_by_expr(item, &scope, &projections, catalog, params)?;
        order_by.push(BoundOrderBy {
            expr: bound_expr,
            order: item.order.unwrap_or(SortOrder::Asc),
            nulls: item.nulls,
        });
    }

    let empty_scope = BindScope::default();
    let limit = stmt
        .limit
        .as_ref()
        .map(|e| bind_expr_in_scope(e, &empty_scope, catalog, params))
        .transpose()?;
    let offset = stmt
        .offset
        .as_ref()
        .map(|e| bind_expr_in_scope(e, &empty_scope, catalog, params))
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

fn bind_join_clause(
    jc: &JoinClause,
    scope: &mut BindScope,
    catalog: &Catalog,
    params: &mut ParamBinder,
) -> Result<BoundJoin, SqlError> {
    if matches!(jc.kind, JoinKind::NaturalInner | JoinKind::NaturalLeft) {
        return Err(SqlError::Exec("NATURAL JOIN is not yet supported".into()));
    }

    let left_sources_len = scope.sources.len();
    let (right_src, right_explicit) = bind_table_ref(&jc.table, catalog, params)?;
    scope.push_source(&right_src, right_explicit);
    let right_source_idx = left_sources_len;

    let on = match &jc.constraint {
        None => None,
        Some(JoinConstraint::On(expr)) => Some(bind_expr_in_scope(expr, scope, catalog, params)?),
        Some(JoinConstraint::Using(cols)) => {
            if cols.is_empty() {
                return Err(SqlError::Bind("USING clause cannot be empty".into()));
            }
            let mut combined: Option<BoundExpr> = None;
            let right_src_meta = &scope.sources[right_source_idx];
            for col in cols {
                // Find column on the left side (sources 0..left_sources_len).
                let mut left_target = None;
                for src in &scope.sources[..left_sources_len] {
                    if let Some(t) = scope.resolve_in_source(src, col) {
                        left_target = Some(t);
                        break;
                    }
                }
                let lt = left_target.ok_or_else(|| {
                    SqlError::Bind(format!("cannot join using column {col} - column not present in left table"))
                })?;
                let rt = scope.resolve_in_source(right_src_meta, col).ok_or_else(|| {
                    SqlError::Bind(format!("cannot join using column {col} - column not present in right table"))
                })?;
                let eq = BoundExpr::BinaryOp {
                    left: Box::new(BoundExpr::Column(lt)),
                    op: BinaryOp::Eq,
                    right: Box::new(BoundExpr::Column(rt)),
                };
                combined = Some(match combined {
                    None => eq,
                    Some(prev) => BoundExpr::BinaryOp {
                        left: Box::new(prev),
                        op: BinaryOp::And,
                        right: Box::new(eq),
                    },
                });
            }
            combined
        }
    };

    Ok(BoundJoin {
        kind: jc.kind,
        source: right_src,
        on,
    })
}

fn bind_order_by_expr(
    item: &OrderByItem,
    scope: &BindScope,
    projections: &[BoundProjection],
    catalog: &Catalog,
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
    // Check if unqualified column matches a table column first, then a projection alias.
    if let Expr::ColumnRef {
        table: None,
        column,
    } = &item.expr
    {
        if let Ok(target) = scope.resolve_column(None, column) {
            return Ok(BoundExpr::Column(target));
        }
        for proj in projections {
            if proj.name.eq_ignore_ascii_case(column) {
                return Ok(proj.expr.clone());
            }
        }
    }
    bind_expr_in_scope(&item.expr, scope, catalog, params)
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
    let empty_scope = BindScope::default();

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
                    bound_row.push(bind_expr_in_scope(expr, &empty_scope, catalog, params)?);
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
    let scope = BindScope::from_single_table(&table);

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
        let expr = bind_expr_in_scope(&assign.value, &scope, catalog, params)?;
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
        .map(|e| bind_expr_in_scope(e, &scope, catalog, params))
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
    let scope = BindScope::from_single_table(&table);
    let where_clause = stmt
        .where_clause
        .as_ref()
        .map(|e| bind_expr_in_scope(e, &scope, catalog, params))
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
            "TEMPORARY tables are not supported".into(),
        ));
    }
    if stmt.without_rowid {
        return Err(SqlError::Exec(
            "WITHOUT ROWID tables are not supported".into(),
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
                e.kind == SchemaObjectKind::Table && e.name.eq_ignore_ascii_case(&tbl.name)
            })
            .map(|e| e.rowid)
    });
    let associated_indexes = existing
        .as_ref()
        .map(|tbl| {
            catalog
                .entries()
                .iter()
                .filter(|e| {
                    e.kind == SchemaObjectKind::Index
                        && e.tbl_name.eq_ignore_ascii_case(&tbl.name)
                })
                .map(|e| (e.rowid, e.rootpage))
                .collect()
        })
        .unwrap_or_default();

    Ok(BoundDropTable {
        name: stmt.name.clone(),
        if_exists: stmt.if_exists,
        existing,
        schema_rowid,
        associated_indexes,
    })
}

fn bind_create_index(
    stmt: &CreateIndexStmt,
    catalog: &Catalog,
) -> Result<BoundCreateIndex, SqlError> {
    if stmt.name.to_ascii_lowercase().starts_with("sqlite_") {
        return Err(SqlError::Bind(format!(
            "object name reserved for internal use: {}",
            stmt.name
        )));
    }
    if stmt.where_clause.is_some() {
        return Err(SqlError::Exec(
            "partial indexes (WHERE clause) are not yet supported".into(),
        ));
    }

    let already_exists = catalog.index(&stmt.name).is_some()
        || catalog.table(&stmt.name).is_some()
        || catalog.view(&stmt.name).is_some();
    if already_exists {
        if stmt.if_not_exists {
            return Ok(BoundCreateIndex {
                stmt: stmt.clone(),
                table: None,
                columns: Vec::new(),
                already_exists: true,
            });
        }
        return Err(SqlError::Bind(format!(
            "index {} already exists",
            stmt.name
        )));
    }

    if stmt.table.eq_ignore_ascii_case("sqlite_schema")
        || stmt.table.eq_ignore_ascii_case("sqlite_master")
    {
        return Err(SqlError::Bind(
            "table sqlite_schema may not be indexed".into(),
        ));
    }

    let table = resolve_bound_table(&stmt.table, None, catalog)?;
    let columns = resolve_index_columns(&table.columns, &stmt.columns)?;

    Ok(BoundCreateIndex {
        stmt: stmt.clone(),
        table: Some(table),
        columns,
        already_exists: false,
    })
}

fn bind_drop_index(
    stmt: &DropIndexStmt,
    catalog: &Catalog,
) -> Result<BoundDropIndex, SqlError> {
    let existing = catalog.index(&stmt.name).cloned();
    if existing.is_none() && !stmt.if_exists {
        return Err(SqlError::Bind(format!("no such index: {}", stmt.name)));
    }
    let schema_rowid = existing.as_ref().and_then(|idx| {
        catalog
            .entries()
            .iter()
            .find(|e| {
                e.kind == SchemaObjectKind::Index && e.name.eq_ignore_ascii_case(&idx.name)
            })
            .map(|e| e.rowid)
    });

    Ok(BoundDropIndex {
        name: stmt.name.clone(),
        if_exists: stmt.if_exists,
        existing,
        schema_rowid,
    })
}

/// Binds an AST expression against an optional single-table scope and parameter binder.
pub fn bind_expr(
    expr: &Expr,
    table: Option<&BoundTable>,
    params: &mut ParamBinder,
) -> Result<BoundExpr, SqlError> {
    let scope = match table {
        Some(t) => BindScope::from_single_table(t),
        None => BindScope::default(),
    };
    bind_expr_in_scope(expr, &scope, &Catalog::default(), params)
}

fn bind_expr_in_scope(
    expr: &Expr,
    scope: &BindScope,
    catalog: &Catalog,
    params: &mut ParamBinder,
) -> Result<BoundExpr, SqlError> {
    match expr {
        Expr::Literal(v) => Ok(BoundExpr::Literal(v.clone())),
        Expr::ColumnRef {
            table: qualifier,
            column,
        } => {
            let target = scope.resolve_column(qualifier.as_deref(), column)?;
            Ok(BoundExpr::Column(target))
        }
        Expr::Param(name) => Ok(BoundExpr::Param(params.bind_param(name)?)),
        Expr::UnaryOp { op, expr } => Ok(BoundExpr::UnaryOp {
            op: *op,
            expr: Box::new(bind_expr_in_scope(expr, scope, catalog, params)?),
        }),
        Expr::BinaryOp { left, op, right } => Ok(BoundExpr::BinaryOp {
            left: Box::new(bind_expr_in_scope(left, scope, catalog, params)?),
            op: *op,
            right: Box::new(bind_expr_in_scope(right, scope, catalog, params)?),
        }),
        Expr::IsNull { expr, negated } => Ok(BoundExpr::IsNull {
            expr: Box::new(bind_expr_in_scope(expr, scope, catalog, params)?),
            negated: *negated,
        }),
        Expr::Between {
            expr,
            low,
            high,
            negated,
        } => Ok(BoundExpr::Between {
            expr: Box::new(bind_expr_in_scope(expr, scope, catalog, params)?),
            low: Box::new(bind_expr_in_scope(low, scope, catalog, params)?),
            high: Box::new(bind_expr_in_scope(high, scope, catalog, params)?),
            negated: *negated,
        }),
        Expr::InList {
            expr,
            list,
            negated,
        } => {
            let b_expr = bind_expr_in_scope(expr, scope, catalog, params)?;
            let mut b_list = Vec::with_capacity(list.len());
            for item in list {
                b_list.push(bind_expr_in_scope(item, scope, catalog, params)?);
            }
            Ok(BoundExpr::InList {
                expr: Box::new(b_expr),
                list: b_list,
                negated: *negated,
            })
        }
        Expr::InSubquery {
            expr,
            subquery,
            negated,
        } => {
            let b_expr = bind_expr_in_scope(expr, scope, catalog, params)?;
            let b_sub = bind_select(subquery, catalog, params)?;
            if b_sub.projections.len() != 1 {
                return Err(SqlError::Bind(format!(
                    "sub-select returns {} columns - expected 1",
                    b_sub.projections.len()
                )));
            }
            Ok(BoundExpr::InSubquery {
                expr: Box::new(b_expr),
                subquery: Box::new(b_sub),
                negated: *negated,
            })
        }
        Expr::Subquery(subquery) => {
            let b_sub = bind_select(subquery, catalog, params)?;
            if b_sub.projections.len() != 1 {
                return Err(SqlError::Bind(format!(
                    "sub-select returns {} columns - expected 1",
                    b_sub.projections.len()
                )));
            }
            Ok(BoundExpr::ScalarSubquery(Box::new(b_sub)))
        }
        Expr::Exists { subquery, negated } => {
            let b_sub = bind_select(subquery, catalog, params)?;
            Ok(BoundExpr::Exists {
                subquery: Box::new(b_sub),
                negated: *negated,
            })
        }
        Expr::Like {
            expr,
            pattern,
            escape,
            negated,
        } => Ok(BoundExpr::Like {
            expr: Box::new(bind_expr_in_scope(expr, scope, catalog, params)?),
            pattern: Box::new(bind_expr_in_scope(pattern, scope, catalog, params)?),
            escape: escape
                .as_ref()
                .map(|e| bind_expr_in_scope(e, scope, catalog, params).map(Box::new))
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
                .map(|e| bind_expr_in_scope(e, scope, catalog, params).map(Box::new))
                .transpose()?;
            let mut b_whens = Vec::with_capacity(when_clauses.len());
            for (w, t) in when_clauses {
                b_whens.push((
                    bind_expr_in_scope(w, scope, catalog, params)?,
                    bind_expr_in_scope(t, scope, catalog, params)?,
                ));
            }
            let b_else = else_clause
                .as_ref()
                .map(|e| bind_expr_in_scope(e, scope, catalog, params).map(Box::new))
                .transpose()?;
            Ok(BoundExpr::Case {
                operand: b_op,
                when_clauses: b_whens,
                else_clause: b_else,
            })
        }
        Expr::Cast { expr, type_name } => Ok(BoundExpr::Cast {
            expr: Box::new(bind_expr_in_scope(expr, scope, catalog, params)?),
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
                        out.push(bind_expr_in_scope(e, scope, catalog, params)?);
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
        Expr::Collate { expr, .. } => bind_expr_in_scope(expr, scope, catalog, params),
        Expr::Parenthesized(inner) => bind_expr_in_scope(inner, scope, catalog, params),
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
    build_bound_table(schema, None, &Catalog::default())
}

/// Helper to check whether a [`SchemaColumn`] list has an `INTEGER PRIMARY KEY`.
pub fn find_ipk_column(columns: &[SchemaColumn]) -> Option<usize> {
    columns.iter().position(|c| c.is_integer_primary_key)
}
