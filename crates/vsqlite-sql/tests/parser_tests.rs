//! Comprehensive unit tests and deterministic malformed/random fuzz tests
//! for the `vsqlite-sql` lexer and recursive-descent parser.

use vsqlite_sql::{
    parse_sql, parse_statement, tokenize, Assignment, BeginKind, BeginStmt, BinaryOp, ColumnDef,
    ColumnConstraint, ConflictAction, CreateIndexStmt, CreateTableStmt, CreateViewStmt,
    DeleteStmt, DropIndexStmt, DropTableStmt, DropViewStmt, Expr, FunctionArgs, IndexedColumn,
    InsertSource, InsertStmt, JoinClause, JoinConstraint, JoinKind, NullsOrder, OrderByItem,
    PragmaStmt, PragmaValue, SelectItem, SelectStmt, SortOrder, SqlError, Statement,
    TableConstraint, TableRef, TokenKind, UnaryOp, UpdateStmt, Value, MAX_PARSE_DEPTH,
};

fn parse_expr_helper(expr_sql: &str) -> Expr {
    let sql = format!("SELECT {expr_sql}");
    match parse_statement(&sql).expect("expression should parse") {
        Statement::Select(s) => match s.columns.into_iter().next().expect("one select item") {
            SelectItem::Expr { expr, .. } => expr,
            other => panic!("expected SelectItem::Expr, got {other:?}"),
        },
        other => panic!("expected Select, got {other:?}"),
    }
}

fn assert_syntax_err(sql: &str) {
    let res = parse_sql(sql);
    assert!(
        matches!(res, Err(SqlError::Syntax(_))),
        "expected Err(SqlError::Syntax(_)) for input {sql:?}, got {res:?}"
    );
}

// ============================================================================
// Lexer tests
// ============================================================================

#[test]
fn lexer_comments_and_whitespace() {
    let sql = "  -- line comment\nSELECT /* block comment */ 1; /* multi\nline */ SELECT 2 -- trailing";
    let tokens = tokenize(sql).expect("tokenize should succeed");
    let kinds: Vec<TokenKind> = tokens.into_iter().map(|t| t.kind).collect();
    assert_eq!(
        kinds,
        vec![
            TokenKind::Ident("SELECT".into()),
            TokenKind::Integer(1),
            TokenKind::Semicolon,
            TokenKind::Ident("SELECT".into()),
            TokenKind::Integer(2),
            TokenKind::Eof,
        ]
    );
}

#[test]
fn lexer_literals_and_params() {
    let sql = "0 42 0x1A 0Xff 12.75 .5 1e3 2.5e-2 'it''s' X'01AB' x'' ? ?1 :name @arg $val";
    let tokens = tokenize(sql).expect("tokenize should succeed");
    let kinds: Vec<TokenKind> = tokens.into_iter().map(|t| t.kind).collect();
    assert_eq!(
        kinds,
        vec![
            TokenKind::Integer(0),
            TokenKind::Integer(42),
            TokenKind::Integer(0x1A),
            TokenKind::Integer(0xff),
            TokenKind::Float(12.75),
            TokenKind::Float(0.5),
            TokenKind::Float(1000.0),
            TokenKind::Float(0.025),
            TokenKind::String("it's".into()),
            TokenKind::Blob(vec![0x01, 0xAB]),
            TokenKind::Blob(vec![]),
            TokenKind::Param(None),
            TokenKind::Param(Some("1".into())),
            TokenKind::Param(Some(":name".into())),
            TokenKind::Param(Some("@arg".into())),
            TokenKind::Param(Some("$val".into())),
            TokenKind::Eof,
        ]
    );
}

#[test]
fn lexer_quoted_identifiers() {
    let sql = r#""a""b" `c``d` [e f]"#;
    let tokens = tokenize(sql).expect("tokenize should succeed");
    let kinds: Vec<TokenKind> = tokens.into_iter().map(|t| t.kind).collect();
    assert_eq!(
        kinds,
        vec![
            TokenKind::QuotedIdent("a\"b".into()),
            TokenKind::QuotedIdent("c`d".into()),
            TokenKind::QuotedIdent("e f".into()),
            TokenKind::Eof,
        ]
    );
}

#[test]
fn lexer_operators_and_punctuation() {
    let sql = "( ) , ; . + - * / % || = == != <> < <= > >= & | ~ << >>";
    let tokens = tokenize(sql).expect("tokenize should succeed");
    let kinds: Vec<TokenKind> = tokens.into_iter().map(|t| t.kind).collect();
    assert_eq!(
        kinds,
        vec![
            TokenKind::LParen,
            TokenKind::RParen,
            TokenKind::Comma,
            TokenKind::Semicolon,
            TokenKind::Dot,
            TokenKind::Plus,
            TokenKind::Minus,
            TokenKind::Star,
            TokenKind::Slash,
            TokenKind::Percent,
            TokenKind::Concat,
            TokenKind::Eq,
            TokenKind::Eq,
            TokenKind::Ne,
            TokenKind::Ne,
            TokenKind::Lt,
            TokenKind::Le,
            TokenKind::Gt,
            TokenKind::Ge,
            TokenKind::BitAnd,
            TokenKind::BitOr,
            TokenKind::BitNot,
            TokenKind::ShiftL,
            TokenKind::ShiftR,
            TokenKind::Eof,
        ]
    );
}

#[test]
fn lexer_overflowing_decimal_promotes_to_float() {
    let tokens = tokenize("99999999999999999999999999999").expect("should promote to float");
    assert!(matches!(tokens[0].kind, TokenKind::Float(_)));
}

#[test]
fn lexer_utf8_identifier_and_string() {
    let sql = "SELECT 'héllo 🌍', naïve FROM über";
    let tokens = tokenize(sql).expect("should tokenize UTF-8");
    assert!(matches!(&tokens[1].kind, TokenKind::String(s) if s == "héllo 🌍"));
    assert!(matches!(&tokens[3].kind, TokenKind::Ident(s) if s == "naïve"));
    assert!(matches!(&tokens[5].kind, TokenKind::Ident(s) if s == "über"));
}

#[test]
fn lexer_span_tracking() {
    let tokens = tokenize("SELECT 42").expect("tokenize");
    assert_eq!(tokens[0].span.start, 0);
    assert_eq!(tokens[0].span.end, 6);
    assert_eq!(tokens[1].span.start, 7);
    assert_eq!(tokens[1].span.end, 9);
    assert_eq!(tokens[2].kind, TokenKind::Eof);
    assert_eq!(tokens[2].span.start, 9);
}

// ============================================================================
// Multi-statement & empty input
// ============================================================================

#[test]
fn parse_empty_and_semicolons() {
    assert_eq!(parse_sql("").expect("empty"), vec![]);
    assert_eq!(parse_sql("   ;;;  -- comment\n; ").expect("semicolons"), vec![]);
    assert!(matches!(parse_statement(""), Err(SqlError::Syntax(_))));
    assert!(matches!(
        parse_statement("SELECT 1; SELECT 2"),
        Err(SqlError::Syntax(_))
    ));
}

#[test]
fn parse_multiple_statements() {
    let stmts = parse_sql("BEGIN; SELECT 1; COMMIT;").expect("multi");
    assert_eq!(stmts.len(), 3);
    assert_eq!(stmts[0], Statement::Begin(BeginStmt { kind: None }));
    assert!(matches!(stmts[1], Statement::Select(_)));
    assert_eq!(stmts[2], Statement::Commit);
}

// ============================================================================
// DDL: CREATE TABLE / DROP TABLE
// ============================================================================

#[test]
fn parse_create_table_full_features() {
    let sql = "\
        CREATE TEMP TABLE IF NOT EXISTS main.items (\
            id INTEGER PRIMARY KEY ASC AUTOINCREMENT, \
            code VARCHAR(32) NOT NULL UNIQUE COLLATE NOCASE, \
            price NUMERIC(10, 2) DEFAULT 0 CHECK (price >= 0), \
            owner_id INTEGER REFERENCES users(id) ON DELETE CASCADE ON UPDATE NO ACTION, \
            CONSTRAINT pk_extra PRIMARY KEY (id, code), \
            UNIQUE (code), \
            CHECK (id > 0), \
            FOREIGN KEY (owner_id) REFERENCES users (id) ON DELETE SET NULL\
        ) WITHOUT ROWID STRICT";
    let stmt = parse_statement(sql).expect("create table should parse");
    assert_eq!(
        stmt,
        Statement::CreateTable(CreateTableStmt {
            if_not_exists: true,
            temporary: true,
            name: "main.items".into(),
            columns: vec![
                ColumnDef {
                    name: "id".into(),
                    type_name: Some("INTEGER".into()),
                    constraints: vec![ColumnConstraint::PrimaryKey {
                        order: Some(SortOrder::Asc),
                        autoincrement: true,
                    }],
                },
                ColumnDef {
                    name: "code".into(),
                    type_name: Some("VARCHAR(32)".into()),
                    constraints: vec![
                        ColumnConstraint::NotNull,
                        ColumnConstraint::Unique,
                        ColumnConstraint::Collate("NOCASE".into()),
                    ],
                },
                ColumnDef {
                    name: "price".into(),
                    type_name: Some("NUMERIC(10, 2)".into()),
                    constraints: vec![
                        ColumnConstraint::Default(Expr::Literal(Value::Integer(0))),
                        ColumnConstraint::Check(Expr::BinaryOp {
                            left: Box::new(Expr::ColumnRef {
                                table: None,
                                column: "price".into(),
                            }),
                            op: BinaryOp::Ge,
                            right: Box::new(Expr::Literal(Value::Integer(0))),
                        }),
                    ],
                },
                ColumnDef {
                    name: "owner_id".into(),
                    type_name: Some("INTEGER".into()),
                    constraints: vec![ColumnConstraint::References {
                        table: "users".into(),
                        columns: vec!["id".into()],
                    }],
                },
            ],
            constraints: vec![
                TableConstraint::PrimaryKey(vec!["id".into(), "code".into()]),
                TableConstraint::Unique(vec!["code".into()]),
                TableConstraint::Check(Expr::BinaryOp {
                    left: Box::new(Expr::ColumnRef {
                        table: None,
                        column: "id".into(),
                    }),
                    op: BinaryOp::Gt,
                    right: Box::new(Expr::Literal(Value::Integer(0))),
                }),
                TableConstraint::ForeignKey {
                    columns: vec!["owner_id".into()],
                    ref_table: "users".into(),
                    ref_columns: vec!["id".into()],
                },
            ],
            without_rowid: true,
        })
    );
}

#[test]
fn parse_create_table_minimal_and_temporary_variants() {
    let stmt = parse_statement("CREATE TEMPORARY TABLE t (a, b NULL DEFAULT (-1))")
        .expect("minimal create table");
    match stmt {
        Statement::CreateTable(ct) => {
            assert!(ct.temporary);
            assert!(!ct.if_not_exists);
            assert!(!ct.without_rowid);
            assert_eq!(ct.columns.len(), 2);
            assert_eq!(ct.columns[0].type_name, None);
        }
        other => panic!("unexpected {other:?}"),
    }
}

#[test]
fn parse_drop_table() {
    assert_eq!(
        parse_statement("DROP TABLE IF EXISTS users").expect("drop table if exists"),
        Statement::DropTable(DropTableStmt {
            if_exists: true,
            name: "users".into(),
        })
    );
    assert_eq!(
        parse_statement("DROP TABLE main.users").expect("drop table"),
        Statement::DropTable(DropTableStmt {
            if_exists: false,
            name: "main.users".into(),
        })
    );
}

// ============================================================================
// DDL: CREATE / DROP INDEX & VIEW
// ============================================================================

#[test]
fn parse_create_and_drop_index() {
    let sql = "CREATE UNIQUE INDEX IF NOT EXISTS idx_u_email ON users (email COLLATE NOCASE DESC, id) WHERE active = 1";
    assert_eq!(
        parse_statement(sql).expect("create index"),
        Statement::CreateIndex(CreateIndexStmt {
            unique: true,
            if_not_exists: true,
            name: "idx_u_email".into(),
            table: "users".into(),
            columns: vec![
                IndexedColumn {
                    // Note: `parse_expr()` consumes `COLLATE NOCASE` into `Expr::Collate`
                    // before `parse_create_index_rest()` checks for `COLLATE`.
                    expr: Expr::Collate {
                        expr: Box::new(Expr::ColumnRef {
                            table: None,
                            column: "email".into(),
                        }),
                        collation: "NOCASE".into(),
                    },
                    collate: None,
                    order: Some(SortOrder::Desc),
                },
                IndexedColumn {
                    expr: Expr::ColumnRef {
                        table: None,
                        column: "id".into(),
                    },
                    collate: None,
                    order: None,
                },
            ],
            where_clause: Some(Expr::BinaryOp {
                left: Box::new(Expr::ColumnRef {
                    table: None,
                    column: "active".into(),
                }),
                op: BinaryOp::Eq,
                right: Box::new(Expr::Literal(Value::Integer(1))),
            }),
        })
    );

    assert_eq!(
        parse_statement("DROP INDEX IF EXISTS idx_u_email").expect("drop index"),
        Statement::DropIndex(DropIndexStmt {
            if_exists: true,
            name: "idx_u_email".into(),
        })
    );
}

#[test]
fn parse_create_and_drop_view() {
    let sql = "CREATE TEMP VIEW IF NOT EXISTS v_active (id, name) AS SELECT id, name FROM users WHERE active = 1";
    let stmt = parse_statement(sql).expect("create view");
    match stmt {
        Statement::CreateView(CreateViewStmt {
            temporary,
            if_not_exists,
            name,
            columns,
            query,
            ..
        }) => {
            assert!(temporary);
            assert!(if_not_exists);
            assert_eq!(name, "v_active");
            assert_eq!(columns, vec!["id", "name"]);
            assert_eq!(query.columns.len(), 2);
        }
        other => panic!("unexpected {other:?}"),
    }

    assert_eq!(
        parse_statement("DROP VIEW v_active").expect("drop view"),
        Statement::DropView(DropViewStmt {
            if_exists: false,
            name: "v_active".into(),
        })
    );
    assert_eq!(
        parse_statement("DROP VIEW IF EXISTS v_active").expect("drop view if exists"),
        Statement::DropView(DropViewStmt {
            if_exists: true,
            name: "v_active".into(),
        })
    );
}

// ============================================================================
// DML: INSERT, UPDATE, DELETE
// ============================================================================

#[test]
fn parse_insert_variants() {
    let stmt = parse_statement("INSERT OR REPLACE INTO t (a, b) VALUES (1, 'x'), (2, 'y')")
        .expect("insert values");
    assert_eq!(
        stmt,
        Statement::Insert(InsertStmt {
            or_action: Some(ConflictAction::Replace),
            table: "t".into(),
            columns: vec!["a".into(), "b".into()],
            source: InsertSource::Values(vec![
                vec![
                    Expr::Literal(Value::Integer(1)),
                    Expr::Literal(Value::Text("x".into())),
                ],
                vec![
                    Expr::Literal(Value::Integer(2)),
                    Expr::Literal(Value::Text("y".into())),
                ],
            ]),
        })
    );

    let stmt_ignore = parse_statement("INSERT OR IGNORE INTO t SELECT a FROM s")
        .expect("insert select");
    assert!(matches!(
        stmt_ignore,
        Statement::Insert(InsertStmt {
            or_action: Some(ConflictAction::Ignore),
            source: InsertSource::Select(_),
            ..
        })
    ));

    let stmt_default = parse_statement("INSERT OR ABORT INTO t DEFAULT VALUES")
        .expect("insert default values");
    assert!(matches!(
        stmt_default,
        Statement::Insert(InsertStmt {
            or_action: Some(ConflictAction::Abort),
            source: InsertSource::DefaultValues,
            ..
        })
    ));

    assert!(matches!(
        parse_statement("INSERT OR ROLLBACK INTO t VALUES (1)").expect("or rollback"),
        Statement::Insert(InsertStmt {
            or_action: Some(ConflictAction::Rollback),
            ..
        })
    ));
    assert!(matches!(
        parse_statement("INSERT OR FAIL INTO t VALUES (1)").expect("or fail"),
        Statement::Insert(InsertStmt {
            or_action: Some(ConflictAction::Fail),
            ..
        })
    ));
}

#[test]
fn parse_update_and_delete() {
    let upd = parse_statement("UPDATE OR IGNORE users SET name = 'bob', age = age + 1 WHERE id = 7")
        .expect("update");
    assert_eq!(
        upd,
        Statement::Update(UpdateStmt {
            or_action: Some(ConflictAction::Ignore),
            table: "users".into(),
            assignments: vec![
                Assignment {
                    column: "name".into(),
                    value: Expr::Literal(Value::Text("bob".into())),
                },
                Assignment {
                    column: "age".into(),
                    value: Expr::BinaryOp {
                        left: Box::new(Expr::ColumnRef {
                            table: None,
                            column: "age".into(),
                        }),
                        op: BinaryOp::Add,
                        right: Box::new(Expr::Literal(Value::Integer(1))),
                    },
                },
            ],
            where_clause: Some(Expr::BinaryOp {
                left: Box::new(Expr::ColumnRef {
                    table: None,
                    column: "id".into(),
                }),
                op: BinaryOp::Eq,
                right: Box::new(Expr::Literal(Value::Integer(7))),
            }),
        })
    );

    let del = parse_statement("DELETE FROM users WHERE id = 7").expect("delete");
    assert_eq!(
        del,
        Statement::Delete(DeleteStmt {
            table: "users".into(),
            where_clause: Some(Expr::BinaryOp {
                left: Box::new(Expr::ColumnRef {
                    table: None,
                    column: "id".into(),
                }),
                op: BinaryOp::Eq,
                right: Box::new(Expr::Literal(Value::Integer(7))),
            }),
        })
    );

    assert_eq!(
        parse_statement("DELETE FROM logs").expect("delete all"),
        Statement::Delete(DeleteStmt {
            table: "logs".into(),
            where_clause: None,
        })
    );
}

// ============================================================================
// DML: SELECT (DISTINCT, JOINs, GROUP BY, HAVING, ORDER BY, LIMIT/OFFSET, subqueries)
// ============================================================================

#[test]
fn parse_select_full_clauses_and_joins() {
    let sql = "\
        SELECT DISTINCT *, u.*, u.id AS uid, COUNT(DISTINCT o.id) cnt \
        FROM users u \
        INNER JOIN orders o ON u.id = o.user_id \
        LEFT OUTER JOIN profiles p USING (user_id) \
        CROSS JOIN flags f \
        NATURAL JOIN prefs \
        NATURAL LEFT JOIN notes \
        WHERE u.active = 1 \
        GROUP BY u.id \
        HAVING COUNT(*) > 0 \
        ORDER BY u.name ASC NULLS FIRST, u.id DESC NULLS LAST \
        LIMIT 10 OFFSET 20";
    let stmt = parse_statement(sql).expect("select full");
    let s = match stmt {
        Statement::Select(s) => s,
        other => panic!("expected Select, got {other:?}"),
    };

    assert!(s.distinct);
    assert_eq!(s.columns.len(), 4);
    assert_eq!(s.columns[0], SelectItem::Wildcard);
    assert_eq!(s.columns[1], SelectItem::QualifiedWildcard("u".into()));
    assert!(matches!(
        &s.columns[2],
        SelectItem::Expr {
            alias: Some(a),
            ..
        } if a == "uid"
    ));
    assert!(matches!(
        &s.columns[3],
        SelectItem::Expr {
            expr: Expr::FunctionCall {
                name,
                distinct: true,
                ..
            },
            alias: Some(a),
        } if name == "COUNT" && a == "cnt"
    ));

    assert_eq!(
        s.from,
        Some(TableRef::Table {
            name: "users".into(),
            alias: Some("u".into()),
        })
    );
    assert_eq!(s.joins.len(), 5);
    assert!(matches!(
        &s.joins[0],
        JoinClause {
            kind: JoinKind::Inner,
            constraint: Some(JoinConstraint::On(_)),
            ..
        }
    ));
    assert!(matches!(
        &s.joins[1],
        JoinClause {
            kind: JoinKind::Left,
            constraint: Some(JoinConstraint::Using(cols)),
            ..
        } if cols == &vec!["user_id".to_string()]
    ));
    assert_eq!(s.joins[2].kind, JoinKind::Cross);
    assert_eq!(s.joins[3].kind, JoinKind::NaturalInner);
    assert_eq!(s.joins[4].kind, JoinKind::NaturalLeft);

    assert!(s.where_clause.is_some());
    assert_eq!(s.group_by.len(), 1);
    assert!(s.having.is_some());
    assert_eq!(
        s.order_by,
        vec![
            OrderByItem {
                expr: Expr::ColumnRef {
                    table: Some("u".into()),
                    column: "name".into(),
                },
                order: Some(SortOrder::Asc),
                nulls: Some(NullsOrder::First),
            },
            OrderByItem {
                expr: Expr::ColumnRef {
                    table: Some("u".into()),
                    column: "id".into(),
                },
                order: Some(SortOrder::Desc),
                nulls: Some(NullsOrder::Last),
            },
        ]
    );
    assert_eq!(s.limit, Some(Expr::Literal(Value::Integer(10))));
    assert_eq!(s.offset, Some(Expr::Literal(Value::Integer(20))));
}

#[test]
fn parse_select_limit_comma_and_subquery_from() {
    let stmt = parse_statement("SELECT x FROM (SELECT 1 AS x) sub LIMIT 5, 10")
        .expect("subquery + limit off, count");
    match stmt {
        Statement::Select(SelectStmt {
            from,
            limit,
            offset,
            ..
        }) => {
            assert!(matches!(
                from,
                Some(TableRef::Subquery {
                    alias: Some(a),
                    ..
                }) if a == "sub"
            ));
            // SQLite `LIMIT offset, count`
            assert_eq!(limit, Some(Expr::Literal(Value::Integer(10))));
            assert_eq!(offset, Some(Expr::Literal(Value::Integer(5))));
        }
        other => panic!("unexpected {other:?}"),
    }
}

// ============================================================================
// Transactions & PRAGMA
// ============================================================================

#[test]
fn parse_transactions_and_pragmas() {
    assert_eq!(
        parse_statement("BEGIN").expect("begin"),
        Statement::Begin(BeginStmt { kind: None })
    );
    assert_eq!(
        parse_statement("BEGIN DEFERRED TRANSACTION").expect("begin deferred"),
        Statement::Begin(BeginStmt {
            kind: Some(BeginKind::Deferred),
        })
    );
    assert_eq!(
        parse_statement("BEGIN IMMEDIATE").expect("begin immediate"),
        Statement::Begin(BeginStmt {
            kind: Some(BeginKind::Immediate),
        })
    );
    assert_eq!(
        parse_statement("BEGIN EXCLUSIVE TRANSACTION").expect("begin exclusive"),
        Statement::Begin(BeginStmt {
            kind: Some(BeginKind::Exclusive),
        })
    );
    assert_eq!(parse_statement("COMMIT").expect("commit"), Statement::Commit);
    assert_eq!(
        parse_statement("END TRANSACTION").expect("end tx"),
        Statement::Commit
    );
    assert_eq!(
        parse_statement("ROLLBACK").expect("rollback"),
        Statement::Rollback
    );
    assert_eq!(
        parse_statement("ROLLBACK TRANSACTION").expect("rollback tx"),
        Statement::Rollback
    );

    assert_eq!(
        parse_statement("PRAGMA foreign_keys = ON").expect("pragma eq ident"),
        Statement::Pragma(PragmaStmt {
            name: "foreign_keys".into(),
            value: Some(PragmaValue::Ident("ON".into())),
        })
    );
    assert_eq!(
        parse_statement("PRAGMA cache_size(-2000)").expect("pragma paren int"),
        Statement::Pragma(PragmaStmt {
            name: "cache_size".into(),
            value: Some(PragmaValue::Integer(-2000)),
        })
    );
    assert_eq!(
        parse_statement("PRAGMA main.table_info('users')").expect("pragma string"),
        Statement::Pragma(PragmaStmt {
            name: "main.table_info".into(),
            value: Some(PragmaValue::String("users".into())),
        })
    );
    assert_eq!(
        parse_statement("PRAGMA user_version").expect("pragma query"),
        Statement::Pragma(PragmaStmt {
            name: "user_version".into(),
            value: None,
        })
    );
    assert_eq!(
        parse_statement("PRAGMA sample = 1.25").expect("pragma float"),
        Statement::Pragma(PragmaStmt {
            name: "sample".into(),
            value: Some(PragmaValue::Float(1.25)),
        })
    );
}

// ============================================================================
// Expressions
// ============================================================================

#[test]
fn parse_expr_precedence_and_unary_ops() {
    // 1 + 2 * 3 => Add(1, Mul(2, 3))
    let expr = parse_expr_helper("1 + 2 * 3");
    assert_eq!(
        expr,
        Expr::BinaryOp {
            left: Box::new(Expr::Literal(Value::Integer(1))),
            op: BinaryOp::Add,
            right: Box::new(Expr::BinaryOp {
                left: Box::new(Expr::Literal(Value::Integer(2))),
                op: BinaryOp::Mul,
                right: Box::new(Expr::Literal(Value::Integer(3))),
            }),
        }
    );

    // Unary +, -, ~, NOT
    assert!(matches!(
        parse_expr_helper("-+~1"),
        Expr::UnaryOp {
            op: UnaryOp::Minus,
            ..
        }
    ));
    assert!(matches!(
        parse_expr_helper("NOT a AND b OR c"),
        Expr::BinaryOp {
            op: BinaryOp::Or,
            ..
        }
    ));

    // Concat ||
    assert_eq!(
        parse_expr_helper("'a' || 'b'"),
        Expr::BinaryOp {
            left: Box::new(Expr::Literal(Value::Text("a".into()))),
            op: BinaryOp::Concat,
            right: Box::new(Expr::Literal(Value::Text("b".into()))),
        }
    );
}

#[test]
fn parse_expr_case_cast_predicates_exists_functions() {
    // Simple CASE
    let simple_case = parse_expr_helper("CASE x WHEN 1 THEN 'a' WHEN 2 THEN 'b' ELSE 'c' END");
    assert!(matches!(
        simple_case,
        Expr::Case {
            operand: Some(_),
            when_clauses,
            else_clause: Some(_),
        } if when_clauses.len() == 2
    ));

    // Searched CASE
    let searched_case = parse_expr_helper("CASE WHEN x > 0 THEN 1 END");
    assert!(matches!(
        searched_case,
        Expr::Case {
            operand: None,
            when_clauses,
            else_clause: None,
        } if when_clauses.len() == 1
    ));

    // CAST
    let cast = parse_expr_helper("CAST('42' AS INTEGER)");
    assert_eq!(
        cast,
        Expr::Cast {
            expr: Box::new(Expr::Literal(Value::Text("42".into()))),
            type_name: "INTEGER".into(),
        }
    );

    // IS NULL / IS NOT NULL / BETWEEN / IN (list) / IN (SELECT ...) / LIKE ... ESCAPE
    assert!(matches!(
        parse_expr_helper("a IS NULL"),
        Expr::IsNull { negated: false, .. }
    ));
    assert!(matches!(
        parse_expr_helper("a IS NOT NULL"),
        Expr::IsNull { negated: true, .. }
    ));
    assert!(matches!(
        parse_expr_helper("a BETWEEN 1 AND 10"),
        Expr::Between { negated: false, .. }
    ));
    assert!(matches!(
        parse_expr_helper("a NOT BETWEEN 1 AND 10"),
        Expr::Between { negated: true, .. }
    ));
    assert!(matches!(
        parse_expr_helper("a IN (1, 2, 3)"),
        Expr::InList {
            negated: false,
            list,
            ..
        } if list.len() == 3
    ));
    assert!(matches!(
        parse_expr_helper("a NOT IN (SELECT id FROM t)"),
        Expr::InSubquery { negated: true, .. }
    ));
    assert!(matches!(
        parse_expr_helper("s LIKE '%foo%' ESCAPE '\\'"),
        Expr::Like {
            escape: Some(_),
            negated: false,
            ..
        }
    ));

    // EXISTS / NOT EXISTS
    assert!(matches!(
        parse_expr_helper("EXISTS (SELECT 1)"),
        Expr::Exists { negated: false, .. }
    ));
    assert!(matches!(
        parse_expr_helper("NOT EXISTS (SELECT 1)"),
        Expr::Exists { negated: true, .. }
    ));

    // Function calls: COUNT(*), COUNT(DISTINCT x), coalesce(a, b)
    assert_eq!(
        parse_expr_helper("COUNT(*)"),
        Expr::FunctionCall {
            name: "COUNT".into(),
            args: FunctionArgs::Wildcard,
            distinct: false,
        }
    );
    assert!(matches!(
        parse_expr_helper("COUNT(DISTINCT x)"),
        Expr::FunctionCall {
            name,
            args: FunctionArgs::Exprs(_),
            distinct: true,
        } if name == "COUNT"
    ));

    // Bound parameters inside expressions
    assert_eq!(parse_expr_helper("?"), Expr::Param(None));
    assert_eq!(parse_expr_helper("?1"), Expr::Param(Some("1".into())));
    assert_eq!(parse_expr_helper(":name"), Expr::Param(Some(":name".into())));
    assert_eq!(parse_expr_helper("@name"), Expr::Param(Some("@name".into())));
    assert_eq!(parse_expr_helper("$name"), Expr::Param(Some("$name".into())));

    // Quoted identifiers as column/table refs
    assert_eq!(
        parse_expr_helper(r#"`t`."select""#),
        Expr::ColumnRef {
            table: Some("t".into()),
            column: "select".into(),
        }
    );
    assert_eq!(
        parse_expr_helper("[weird col]"),
        Expr::ColumnRef {
            table: None,
            column: "weird col".into(),
        }
    );
}

// ============================================================================
// Malformed SQL, nesting limits, and deterministic fuzzing
// ============================================================================

#[test]
fn malformed_sql_and_unterminated_tokens() {
    let cases = [
        "SELECT",
        "SELECT 1 +",
        "SELECT (1 + 2",
        "SELECT 'unterminated",
        "SELECT \"unterminated",
        "SELECT `unterminated",
        "SELECT [unterminated",
        "SELECT /* unterminated comment",
        "SELECT X'0102",
        "SELECT X'ABC'",
        "SELECT X'ZZ'",
        "SELECT 0x",
        "SELECT 1e",
        "SELECT :",
        "SELECT @",
        "SELECT $",
        "SELECT CASE END",
        "SELECT CAST(1 AS)",
        "CREATE UNIQUE TABLE t (a INT)",
        "CREATE TEMP INDEX i ON t (a)",
        "CREATE UNIQUE VIEW v AS SELECT 1",
        "CREATE TABLE t (a INT,)",
        "CREATE TABLE t ()",
        "DROP TRIGGER tr",
        "INSERT INTO t",
        "UPDATE t SET a =",
        "DELETE t",
        "SELECT 1 FROM t NATURAL CROSS JOIN u",
        "SELECT 1 FROM t NATURAL",
        "SELECT 1 ORDER BY a NULLS",
        "SELECT 1 SELECT 2",
        "BOGUS STATEMENT",
    ];
    for sql in cases {
        assert_syntax_err(sql);
    }
}

#[test]
fn deep_nesting_exceeding_max_parse_depth_errors_cleanly() {
    let depth = MAX_PARSE_DEPTH + 10;
    let open = "(".repeat(depth);
    let close = ")".repeat(depth);
    let sql = format!("SELECT {open}1{close}");
    assert_syntax_err(&sql);

    let nots = "NOT ".repeat(depth);
    let sql_not = format!("SELECT {nots}1");
    assert_syntax_err(&sql_not);

    let negs = "-".repeat(depth);
    let sql_neg = format!("SELECT {negs}1");
    assert_syntax_err(&sql_neg);
}

/// Simple deterministic xorshift64 PRNG so fuzz tests are reproducible with zero deps.
struct XorShift64(u64);

impl XorShift64 {
    fn next_u64(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }

    fn next_usize(&mut self, upper: usize) -> usize {
        (self.next_u64() as usize) % upper
    }
}

#[test]
fn deterministic_fuzz_random_ascii_and_utf8() {
    let mut rng = XorShift64(0xDEAD_BEEF_CAFE_BABE);
    let keywords = [
        "SELECT", "FROM", "WHERE", "INSERT", "INTO", "VALUES", "UPDATE", "SET", "DELETE",
        "CREATE", "TABLE", "INDEX", "VIEW", "DROP", "BEGIN", "COMMIT", "ROLLBACK", "PRAGMA",
        "JOIN", "ON", "USING", "GROUP", "BY", "HAVING", "ORDER", "LIMIT", "OFFSET", "CASE",
        "WHEN", "THEN", "ELSE", "END", "CAST", "AS", "AND", "OR", "NOT", "IS", "NULL", "IN",
        "BETWEEN", "LIKE", "ESCAPE", "EXISTS", "DISTINCT", "PRIMARY", "KEY", "UNIQUE",
        "DEFAULT", "CHECK", "COLLATE", "REFERENCES", "WITHOUT", "ROWID", "(", ")", ",", ";",
        ".", "+", "-", "*", "/", "%", "=", "==", "!=", "<>", "<", "<=", ">", ">=", "||",
        "&", "|", "~", "<<", ">>", "?", "?1", ":a", "@b", "$c", "'s'", "\"q\"", "`r`", "[t]",
        "X'0F'", "--", "/*", "*/", "123", "1.5", " ", "\n", "\t",
    ];

    // 600 token-soup SQL strings (must never panic; errors must be SqlError::Syntax)
    for _ in 0..600 {
        let len = rng.next_usize(24);
        let mut s = String::new();
        for _ in 0..len {
            let tok = keywords[rng.next_usize(keywords.len())];
            s.push_str(tok);
            if rng.next_usize(3) == 0 {
                s.push(' ');
            }
        }
        if let Err(err) = parse_sql(&s) {
            assert!(
                matches!(err, SqlError::Syntax(_)),
                "unexpected non-Syntax error for {s:?}: {err:?}"
            );
        }
    }

    // 400 random arbitrary UTF-8 strings
    let utf8_pool = [
        'a', 'Z', '0', '9', '_', ' ', '\t', '\n', '\r', '\'', '"', '`', '[', ']', '(', ')',
        ',', ';', '.', ':', '@', '$', '?', '+', '-', '*', '/', '%', '=', '!', '<', '>', '&',
        '|', '~', '\\', '#', '^', '{', '}', 'é', '中', 'λ', 'ж', '🦀', '😀', '\0',
    ];
    for _ in 0..400 {
        let len = rng.next_usize(64);
        let mut s = String::with_capacity(len * 2);
        for _ in 0..len {
            s.push(utf8_pool[rng.next_usize(utf8_pool.len())]);
        }
        if let Err(err) = parse_sql(&s) {
            assert!(
                matches!(err, SqlError::Syntax(_)),
                "unexpected non-Syntax error for {s:?}: {err:?}"
            );
        }
    }

    // 200 arbitrary ASCII strings generated directly from byte values 0..=127
    for _ in 0..200 {
        let len = rng.next_usize(48);
        let mut s = String::with_capacity(len);
        for _ in 0..len {
            let b = (rng.next_u64() & 0x7F) as u8;
            s.push(b as char);
        }
        if let Err(err) = parse_sql(&s) {
            assert!(
                matches!(err, SqlError::Syntax(_)),
                "unexpected non-Syntax error for {s:?}: {err:?}"
            );
        }
    }
}
