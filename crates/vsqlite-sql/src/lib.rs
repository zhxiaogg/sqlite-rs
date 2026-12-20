//! `vsqlite-sql` — SQLite3 dynamic values, type affinity, 3-valued logic,
//! `sqlite_schema` catalog loader, recursive-descent SQL parser, verified
//! connection transaction state machine, and typed relational executor.

#![forbid(unsafe_code)]

use std::fmt;

pub mod ast;
pub mod binder;
pub mod catalog;
pub mod conn;
pub mod exec;
pub mod expr;
pub mod lexer;
pub mod parser;
pub mod plan;
pub mod tx;
pub mod value;

pub use ast::*;
pub use catalog::{
    load_catalog, load_catalog_from_bytes, Catalog, IndexSchema, SchemaColumn, SchemaEntry,
    SchemaObjectKind, TableSchema, ViewSchema,
};
pub use conn::{Connection, ExecResult, PreparedStatement, QueryResult, Row, SharedSimDisk};
pub use lexer::{tokenize, Span, Token, TokenKind};
pub use parser::{parse_sql, parse_statement, MAX_PARSE_DEPTH};
pub use tx::{TxError, TxMachine, TxState};
pub use value::{
    compare_value, sql_eq, sql_ge, sql_gt, sql_is, sql_is_not, sql_le, sql_lt, sql_ne, Affinity,
    TriBool, Value,
};

/// Unified error type for `vsqlite-sql` operations.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SqlError {
    /// Lexical or syntactic error in SQL text.
    Syntax(String),
    /// Corrupt database, `sqlite_schema` row, or invalid UTF-8 / record payload.
    Corrupt(String),
    /// Illegal connection transaction state transition or write outside active write tx.
    TxState(TxError),
    /// Underlying `vsqlite-core` storage or decoding error.
    Core(vsqlite_core::Error),
    /// Underlying `vsqlite-core` pager error.
    Pager(vsqlite_core::PagerError),
    /// Schema resolution or semantic binding error (unknown table/column, arity mismatch, etc.).
    Bind(String),
    /// SQL constraint violation (`NOT NULL`, `PRIMARY KEY` / `UNIQUE`, datatype mismatch).
    Constraint(String),
    /// Runtime execution or unsupported feature error.
    Exec(String),
}

impl fmt::Display for SqlError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            SqlError::Syntax(msg) => write!(f, "SQL syntax error: {msg}"),
            SqlError::Corrupt(msg) => write!(f, "corrupt database/schema: {msg}"),
            SqlError::TxState(err) => write!(f, "transaction state error: {err}"),
            SqlError::Core(err) => write!(f, "storage core error: {err:?}"),
            SqlError::Pager(err) => write!(f, "pager error: {err:?}"),
            SqlError::Bind(msg) => write!(f, "bind error: {msg}"),
            SqlError::Constraint(msg) => write!(f, "constraint failed: {msg}"),
            SqlError::Exec(msg) => write!(f, "execution error: {msg}"),
        }
    }
}

impl std::error::Error for SqlError {}

impl From<vsqlite_core::Error> for SqlError {
    fn from(err: vsqlite_core::Error) -> Self {
        SqlError::Core(err)
    }
}

impl From<vsqlite_core::PagerError> for SqlError {
    fn from(err: vsqlite_core::PagerError) -> Self {
        SqlError::Pager(err)
    }
}

impl From<TxError> for SqlError {
    fn from(err: TxError) -> Self {
        SqlError::TxState(err)
    }
}
