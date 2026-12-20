//! SQLite3-dialect Abstract Syntax Tree (AST) definitions.

use crate::value::Value;

/// Top-level SQL statement.
#[derive(Debug, Clone, PartialEq)]
pub enum Statement {
    CreateTable(CreateTableStmt),
    DropTable(DropTableStmt),
    CreateIndex(CreateIndexStmt),
    DropIndex(DropIndexStmt),
    CreateView(CreateViewStmt),
    DropView(DropViewStmt),
    Insert(InsertStmt),
    Select(SelectStmt),
    Update(UpdateStmt),
    Delete(DeleteStmt),
    Begin(BeginStmt),
    Commit,
    Rollback,
    Pragma(PragmaStmt),
    ExplainQueryPlan(Box<SelectStmt>),
}

/// `CREATE [TEMP|TEMPORARY] TABLE [IF NOT EXISTS] name (...) [WITHOUT ROWID]`.
#[derive(Debug, Clone, PartialEq)]
pub struct CreateTableStmt {
    pub if_not_exists: bool,
    pub temporary: bool,
    pub name: String,
    pub columns: Vec<ColumnDef>,
    pub constraints: Vec<TableConstraint>,
    pub without_rowid: bool,
}

/// A column definition inside `CREATE TABLE`.
#[derive(Debug, Clone, PartialEq)]
pub struct ColumnDef {
    pub name: String,
    pub type_name: Option<String>,
    pub constraints: Vec<ColumnConstraint>,
}

/// Column-level constraints inside `CREATE TABLE`.
#[derive(Debug, Clone, PartialEq)]
pub enum ColumnConstraint {
    PrimaryKey {
        order: Option<SortOrder>,
        autoincrement: bool,
    },
    NotNull,
    Unique,
    Default(Expr),
    Check(Expr),
    Collate(String),
    References {
        table: String,
        columns: Vec<String>,
    },
}

/// Table-level constraints inside `CREATE TABLE`.
#[derive(Debug, Clone, PartialEq)]
pub enum TableConstraint {
    PrimaryKey(Vec<String>),
    Unique(Vec<String>),
    Check(Expr),
    ForeignKey {
        columns: Vec<String>,
        ref_table: String,
        ref_columns: Vec<String>,
    },
}

/// `DROP TABLE [IF EXISTS] name`.
#[derive(Debug, Clone, PartialEq)]
pub struct DropTableStmt {
    pub if_exists: bool,
    pub name: String,
}

/// `CREATE [UNIQUE] INDEX [IF NOT EXISTS] name ON table (cols...) [WHERE expr]`.
#[derive(Debug, Clone, PartialEq)]
pub struct CreateIndexStmt {
    pub unique: bool,
    pub if_not_exists: bool,
    pub name: String,
    pub table: String,
    pub columns: Vec<IndexedColumn>,
    pub where_clause: Option<Expr>,
}

/// Indexed column expression and optional sort order.
#[derive(Debug, Clone, PartialEq)]
pub struct IndexedColumn {
    pub expr: Expr,
    pub collate: Option<String>,
    pub order: Option<SortOrder>,
}

/// `DROP INDEX [IF EXISTS] name`.
#[derive(Debug, Clone, PartialEq)]
pub struct DropIndexStmt {
    pub if_exists: bool,
    pub name: String,
}

/// `CREATE [TEMP|TEMPORARY] VIEW [IF NOT EXISTS] name [(cols...)] AS select`.
#[derive(Debug, Clone, PartialEq)]
pub struct CreateViewStmt {
    pub temporary: bool,
    pub if_not_exists: bool,
    pub name: String,
    pub columns: Vec<String>,
    pub query: SelectStmt,
    /// Original `CREATE VIEW ...` SQL text captured by the parser for persistence in `sqlite_schema`.
    pub raw_sql: String,
}

/// `DROP VIEW [IF EXISTS] name`.
#[derive(Debug, Clone, PartialEq)]
pub struct DropViewStmt {
    pub if_exists: bool,
    pub name: String,
}

/// Conflict resolution clause (`OR REPLACE`, `OR IGNORE`, etc.).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ConflictAction {
    Rollback,
    Abort,
    Fail,
    Ignore,
    Replace,
}

/// `INSERT [OR conflict] INTO table [(cols...)] VALUES (...) | SELECT ... | DEFAULT VALUES`.
#[derive(Debug, Clone, PartialEq)]
pub struct InsertStmt {
    pub or_action: Option<ConflictAction>,
    pub table: String,
    pub columns: Vec<String>,
    pub source: InsertSource,
}

/// Data source for an `INSERT` statement.
#[derive(Debug, Clone, PartialEq)]
pub enum InsertSource {
    Values(Vec<Vec<Expr>>),
    Select(Box<SelectStmt>),
    DefaultValues,
}

/// Compound set operator combining two `SELECT` queries.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CompoundOp {
    Union,
    UnionAll,
    Intersect,
    Except,
}

/// A trailing compound branch (`UNION [ALL] | INTERSECT | EXCEPT SELECT ...`).
#[derive(Debug, Clone, PartialEq)]
pub struct CompoundSelect {
    pub op: CompoundOp,
    pub select: Box<SelectStmt>,
}

/// `SELECT [DISTINCT] cols [FROM ...] [JOIN ...] [WHERE ...] [GROUP BY ...] [HAVING ...] [UNION ...] [ORDER BY ...] [LIMIT ...] [OFFSET ...]`.
#[derive(Debug, Clone, PartialEq)]
pub struct SelectStmt {
    pub distinct: bool,
    pub columns: Vec<SelectItem>,
    pub from: Option<TableRef>,
    pub joins: Vec<JoinClause>,
    pub where_clause: Option<Expr>,
    pub group_by: Vec<Expr>,
    pub having: Option<Expr>,
    pub compound: Vec<CompoundSelect>,
    pub order_by: Vec<OrderByItem>,
    pub limit: Option<Expr>,
    pub offset: Option<Expr>,
}

/// A single projection item in a `SELECT` list.
#[derive(Debug, Clone, PartialEq)]
pub enum SelectItem {
    Wildcard,
    QualifiedWildcard(String),
    Expr {
        expr: Expr,
        alias: Option<String>,
    },
}

/// Table reference in a `FROM` or `JOIN` clause.
#[derive(Debug, Clone, PartialEq)]
pub enum TableRef {
    Table {
        name: String,
        alias: Option<String>,
    },
    Subquery {
        query: Box<SelectStmt>,
        alias: Option<String>,
    },
}

/// Kind of SQL `JOIN`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum JoinKind {
    Inner,
    Left,
    Cross,
    NaturalInner,
    NaturalLeft,
}

/// A `JOIN` clause attached to a `SELECT` statement.
#[derive(Debug, Clone, PartialEq)]
pub struct JoinClause {
    pub kind: JoinKind,
    pub table: TableRef,
    pub constraint: Option<JoinConstraint>,
}

/// `ON expr` or `USING (col1, col2, ...)`.
#[derive(Debug, Clone, PartialEq)]
pub enum JoinConstraint {
    On(Expr),
    Using(Vec<String>),
}

/// Sort direction (`ASC` / `DESC`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SortOrder {
    Asc,
    Desc,
}

/// `NULLS FIRST` / `NULLS LAST` ordering modifier.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum NullsOrder {
    First,
    Last,
}

/// A single item in an `ORDER BY` clause.
#[derive(Debug, Clone, PartialEq)]
pub struct OrderByItem {
    pub expr: Expr,
    pub order: Option<SortOrder>,
    pub nulls: Option<NullsOrder>,
}

/// `UPDATE [OR conflict] table SET col = expr, ... [WHERE expr]`.
#[derive(Debug, Clone, PartialEq)]
pub struct UpdateStmt {
    pub or_action: Option<ConflictAction>,
    pub table: String,
    pub assignments: Vec<Assignment>,
    pub where_clause: Option<Expr>,
}

/// Column assignment `col = expr` inside `UPDATE`.
#[derive(Debug, Clone, PartialEq)]
pub struct Assignment {
    pub column: String,
    pub value: Expr,
}

/// `DELETE FROM table [WHERE expr]`.
#[derive(Debug, Clone, PartialEq)]
pub struct DeleteStmt {
    pub table: String,
    pub where_clause: Option<Expr>,
}

/// `BEGIN [DEFERRED | IMMEDIATE | EXCLUSIVE] [TRANSACTION]`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BeginStmt {
    pub kind: Option<BeginKind>,
}

/// SQLite transaction locking mode for `BEGIN`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BeginKind {
    Deferred,
    Immediate,
    Exclusive,
}

/// `PRAGMA name [= value | (value)]`.
#[derive(Debug, Clone, PartialEq)]
pub struct PragmaStmt {
    pub name: String,
    pub value: Option<PragmaValue>,
}

/// Value argument for a `PRAGMA` statement.
#[derive(Debug, Clone, PartialEq)]
pub enum PragmaValue {
    Ident(String),
    Integer(i64),
    Float(f64),
    String(String),
}

/// SQL expression AST.
#[derive(Debug, Clone, PartialEq)]
pub enum Expr {
    Literal(Value),
    ColumnRef {
        table: Option<String>,
        column: String,
    },
    /// Bound parameter (`?`, `?1`, `:name`, `@name`, `$name`).
    Param(Option<String>),
    UnaryOp {
        op: UnaryOp,
        expr: Box<Expr>,
    },
    BinaryOp {
        left: Box<Expr>,
        op: BinaryOp,
        right: Box<Expr>,
    },
    IsNull {
        expr: Box<Expr>,
        negated: bool,
    },
    Between {
        expr: Box<Expr>,
        low: Box<Expr>,
        high: Box<Expr>,
        negated: bool,
    },
    InList {
        expr: Box<Expr>,
        list: Vec<Expr>,
        negated: bool,
    },
    InSubquery {
        expr: Box<Expr>,
        subquery: Box<SelectStmt>,
        negated: bool,
    },
    Like {
        expr: Box<Expr>,
        pattern: Box<Expr>,
        escape: Option<Box<Expr>>,
        negated: bool,
    },
    Glob {
        expr: Box<Expr>,
        pattern: Box<Expr>,
        negated: bool,
    },
    Case {
        operand: Option<Box<Expr>>,
        when_clauses: Vec<(Expr, Expr)>,
        else_clause: Option<Box<Expr>>,
    },
    Cast {
        expr: Box<Expr>,
        type_name: String,
    },
    FunctionCall {
        name: String,
        args: FunctionArgs,
        distinct: bool,
    },
    Subquery(Box<SelectStmt>),
    Exists {
        subquery: Box<SelectStmt>,
        negated: bool,
    },
    Collate {
        expr: Box<Expr>,
        collation: String,
    },
    Parenthesized(Box<Expr>),
}

/// Arguments to a SQL function call (`fn(*)` vs `fn(a, b)`).
#[derive(Debug, Clone, PartialEq)]
pub enum FunctionArgs {
    Wildcard,
    Exprs(Vec<Expr>),
}

/// Unary expression operators.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum UnaryOp {
    Plus,
    Minus,
    Not,
    BitNot,
}

/// Binary expression operators.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BinaryOp {
    Or,
    And,
    Eq,
    Ne,
    Is,
    IsNot,
    Lt,
    Le,
    Gt,
    Ge,
    Add,
    Sub,
    Mul,
    Div,
    Mod,
    Concat,
    BitAnd,
    BitOr,
    ShiftL,
    ShiftR,
}
