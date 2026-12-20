use criterion::{black_box, criterion_group, criterion_main, BatchSize, Criterion};
use vsqlite_sql::{Connection, SharedSimDisk, Value};

const ROW_COUNT: i64 = 1000;
const BULK_INSERT_COUNT: i64 = 500;
const RANGE_LO: i64 = 400;
const RANGE_HI: i64 = 464;
const TARGET_ID: i64 = 543;

const CREATE_TABLE_SQL: &str =
    "CREATE TABLE bench (id INTEGER PRIMARY KEY, score INTEGER NOT NULL, grp INTEGER NOT NULL, payload TEXT NOT NULL)";
const CREATE_INDEX_SQL: &str = "CREATE INDEX idx_score ON bench(score)";
const INSERT_SQL: &str = "INSERT INTO bench (id, score, grp, payload) VALUES (?, ?, ?, ?)";
const POINT_SELECT_SQL: &str = "SELECT id, payload FROM bench WHERE id = 543";
const RANGE_SELECT_SQL: &str = "SELECT id, score FROM bench WHERE score >= 400 AND score < 464";
const FULL_SCAN_AGG_SQL: &str = "SELECT COUNT(*), SUM(score) FROM bench";

fn score_for_id(id: i64) -> i64 {
    // gcd(37, 1000) == 1, so scores form a permutation of 1..=1000.
    ((id * 37) % ROW_COUNT) + 1
}

fn payload_for_id(id: i64) -> String {
    format!("row-{id:04}-payload-data-0123456789abcdef")
}

fn build_populated_conn() -> Connection<SharedSimDisk> {
    let mut conn = Connection::open_in_memory().expect("open in-memory connection");
    conn.execute(CREATE_TABLE_SQL).expect("create bench table");
    conn.execute(CREATE_INDEX_SQL).expect("create idx_score");
    conn.execute("BEGIN").expect("begin seed tx");
    {
        let mut ins = conn.prepare(INSERT_SQL).expect("prepare seed insert");
        for id in 1..=ROW_COUNT {
            let score = score_for_id(id);
            let grp = id % 10;
            let payload = payload_for_id(id);
            ins.bind(1, Value::Integer(id)).expect("bind id");
            ins.bind(2, Value::Integer(score)).expect("bind score");
            ins.bind(3, Value::Integer(grp)).expect("bind grp");
            ins.bind(4, Value::Text(payload)).expect("bind payload");
            ins.execute().expect("execute seed insert");
        }
    }
    conn.execute("COMMIT").expect("commit seed tx");
    conn
}

fn build_empty_conn() -> Connection<SharedSimDisk> {
    let mut conn = Connection::open_in_memory().expect("open in-memory connection");
    conn.execute(CREATE_TABLE_SQL).expect("create bench table");
    conn
}

fn bench_sql_point_select(c: &mut Criterion) {
    let mut conn = build_populated_conn();
    let mut stmt = conn
        .prepare(POINT_SELECT_SQL)
        .expect("prepare point select");

    // Sanity check outside timed loop.
    let check = stmt.query().expect("point select sanity check");
    assert_eq!(check.rows.len(), 1);
    assert_eq!(check.rows[0][0], Value::Integer(TARGET_ID));

    c.bench_function("sql_point_select", |b| {
        b.iter(|| {
            let res = stmt.query().expect("point select");
            black_box(res.rows.len());
        });
    });
}

fn bench_sql_indexed_range_select_64(c: &mut Criterion) {
    let mut conn = build_populated_conn();
    let mut stmt = conn
        .prepare(RANGE_SELECT_SQL)
        .expect("prepare range select");

    // Sanity check outside timed loop.
    let check = stmt.query().expect("range select sanity check");
    assert_eq!(check.rows.len(), (RANGE_HI - RANGE_LO) as usize);

    c.bench_function("sql_indexed_range_select_64", |b| {
        b.iter(|| {
            let res = stmt.query().expect("indexed range select");
            black_box(res.rows.len());
        });
    });
}

fn bench_sql_full_scan_agg_1000(c: &mut Criterion) {
    let mut conn = build_populated_conn();
    let expected_sum: i64 = (1..=ROW_COUNT).sum();

    let mut group = c.benchmark_group("sql_full_scan_agg_1000");

    let check_batch = conn.query(FULL_SCAN_AGG_SQL).expect("agg mini-batch check");
    assert_eq!(check_batch.rows.len(), 1);
    assert_eq!(check_batch.rows[0][0], Value::Integer(ROW_COUNT));
    assert_eq!(check_batch.rows[0][1], Value::Integer(expected_sum));

    group.bench_function("mini_batch", |b| {
        b.iter(|| {
            let res = conn
                .query(black_box(FULL_SCAN_AGG_SQL))
                .expect("agg mini_batch");
            black_box(res.rows[0][1].clone());
        });
    });

    let check_row = conn
        .query_row_by_row(FULL_SCAN_AGG_SQL)
        .expect("agg row-by-row check");
    assert_eq!(check_row.rows, check_batch.rows);

    group.bench_function("row_by_row", |b| {
        b.iter(|| {
            let res = conn
                .query_row_by_row(black_box(FULL_SCAN_AGG_SQL))
                .expect("agg row_by_row");
            black_box(res.rows[0][1].clone());
        });
    });

    group.finish();
}

fn bench_sql_bulk_insert_500(c: &mut Criterion) {
    let rows: Vec<(i64, i64, i64, String)> = (1..=BULK_INSERT_COUNT)
        .map(|id| (id, score_for_id(id), id % 10, payload_for_id(id)))
        .collect();

    c.bench_function("sql_bulk_insert_500", |b| {
        b.iter_batched(
            build_empty_conn,
            |mut conn| {
                conn.execute("BEGIN").expect("begin bulk insert");
                {
                    let mut ins = conn.prepare(INSERT_SQL).expect("prepare bulk insert");
                    for (id, score, grp, payload) in &rows {
                        ins.bind(1, Value::Integer(*id)).expect("bind id");
                        ins.bind(2, Value::Integer(*score)).expect("bind score");
                        ins.bind(3, Value::Integer(*grp)).expect("bind grp");
                        ins.bind(4, Value::Text(payload.clone()))
                            .expect("bind payload");
                        let out = ins.execute().expect("execute bulk insert");
                        black_box(out);
                    }
                }
                conn.execute("COMMIT").expect("commit bulk insert");
            },
            BatchSize::SmallInput,
        );
    });
}

criterion_group!(
    sql_benches,
    bench_sql_point_select,
    bench_sql_indexed_range_select_64,
    bench_sql_full_scan_agg_1000,
    bench_sql_bulk_insert_500,
);
criterion_main!(sql_benches);
