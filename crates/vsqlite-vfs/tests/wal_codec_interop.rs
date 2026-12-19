use std::fs;
use std::io::Write;
use std::path::PathBuf;
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};

use vsqlite_core::{
    WAL_FORMAT_VERSION, WAL_FRAME_HEADER_SIZE, WAL_HEADER_SIZE, decode_wal_frame_header,
    decode_wal_header, encode_wal_frame_header, encode_wal_header, verify_wal_frame_checksum,
};

static COUNTER: AtomicU64 = AtomicU64::new(0);

struct TempDir {
    path: PathBuf,
}

impl TempDir {
    fn new(prefix: &str) -> Self {
        let id = COUNTER.fetch_add(1, Ordering::Relaxed);
        let pid = std::process::id();
        let path = std::env::temp_dir().join(format!("vsqlite-{prefix}-{pid}-{id}"));
        let _ = fs::remove_dir_all(&path);
        fs::create_dir_all(&path).expect("create temp dir");
        Self { path }
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

fn generate_real_wal(page_size: u32) -> Vec<u8> {
    let dir = TempDir::new(&format!("wal-{page_size}"));
    let db_path = dir.path.join("test.db");
    let wal_path = dir.path.join("test.db-wal");
    let snapshot_path = dir.path.join("captured.wal");

    let sql = format!(
        "PRAGMA page_size = {page_size};\n\
         PRAGMA journal_mode = WAL;\n\
         PRAGMA wal_autocheckpoint = 0;\n\
         CREATE TABLE items (id INTEGER PRIMARY KEY, payload TEXT NOT NULL);\n\
         BEGIN;\n\
         INSERT INTO items (id, payload) VALUES (1, 'alpha');\n\
         INSERT INTO items (id, payload) VALUES (2, 'beta');\n\
         INSERT INTO items (id, payload) VALUES (3, zeroblob(4096));\n\
         COMMIT;\n\
         BEGIN;\n\
         INSERT INTO items (id, payload) VALUES (4, 'gamma');\n\
         UPDATE items SET payload = 'alpha-updated' WHERE id = 1;\n\
         COMMIT;\n\
         .shell cp '{}' '{}'\n",
        wal_path.display(),
        snapshot_path.display()
    );

    let mut child = Command::new("sqlite3")
        .arg(&db_path)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn local sqlite3 binary");

    child
        .stdin
        .as_mut()
        .expect("open stdin")
        .write_all(sql.as_bytes())
        .expect("write sql to sqlite3 stdin");

    let output = child.wait_with_output().expect("wait for sqlite3");

    assert!(
        output.status.success(),
        "sqlite3 failed: stdout={} stderr={}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );

    fs::read(&snapshot_path).expect("read captured .db-wal file")
}

fn verify_wal_bytes_roundtrip(wal_bytes: &[u8], expected_page_size: u32) {
    assert!(
        wal_bytes.len() >= WAL_HEADER_SIZE,
        "WAL file too small: {} bytes",
        wal_bytes.len()
    );

    let header_slice = &wal_bytes[..WAL_HEADER_SIZE];
    let header = decode_wal_header(header_slice).expect("decode real sqlite3 WAL header");
    assert_eq!(header.format_version, WAL_FORMAT_VERSION);
    assert_eq!(header.page_size, expected_page_size);

    let mut reencoded_header = [0u8; WAL_HEADER_SIZE];
    encode_wal_header(&header, &mut reencoded_header).expect("re-encode WAL header");
    assert_eq!(
        &reencoded_header[..],
        header_slice,
        "re-encoded WAL header must match sqlite3 bytes byte-for-byte"
    );

    let page_size = header.page_size as usize;
    let frame_size = WAL_FRAME_HEADER_SIZE + page_size;
    let mut offset = WAL_HEADER_SIZE;
    let mut prev_checksum = (header.checksum_1, header.checksum_2);
    let mut frame_count = 0usize;
    let mut commit_count = 0usize;

    while offset + frame_size <= wal_bytes.len() {
        let fh_slice = &wal_bytes[offset..offset + WAL_FRAME_HEADER_SIZE];
        let page_slice = &wal_bytes[offset + WAL_FRAME_HEADER_SIZE..offset + frame_size];

        let frame = decode_wal_frame_header(fh_slice).expect("decode real sqlite3 frame header");
        assert_eq!(frame.salt_1, header.salt_1);
        assert_eq!(frame.salt_2, header.salt_2);
        assert!(frame.page_number >= 1);

        assert_eq!(
            verify_wal_frame_checksum(&frame, page_slice, prev_checksum, header.endian),
            Ok(true),
            "cumulative checksum mismatch at frame {frame_count} (offset {offset})"
        );

        let mut reencoded_fh = [0u8; WAL_FRAME_HEADER_SIZE];
        encode_wal_frame_header(&frame, &mut reencoded_fh).expect("re-encode frame header");
        assert_eq!(
            &reencoded_fh[..],
            fh_slice,
            "re-encoded frame header {frame_count} must match sqlite3 bytes byte-for-byte"
        );

        prev_checksum = (frame.checksum_1, frame.checksum_2);
        if frame.db_size_after_commit > 0 {
            commit_count += 1;
        }
        frame_count += 1;
        offset += frame_size;
    }

    assert_eq!(
        offset,
        wal_bytes.len(),
        "WAL file should contain an exact integer number of frames"
    );
    assert!(frame_count >= 2, "expected multiple WAL frames, got {frame_count}");
    assert!(commit_count >= 1, "expected at least one commit frame");
}

#[test]
fn interop_sqlite3_wal_default_4096_page_size() {
    let wal_bytes = generate_real_wal(4096);
    verify_wal_bytes_roundtrip(&wal_bytes, 4096);
}

#[test]
fn interop_sqlite3_wal_1024_page_size() {
    let wal_bytes = generate_real_wal(1024);
    verify_wal_bytes_roundtrip(&wal_bytes, 1024);
}

#[test]
fn interop_sqlite3_wal_8192_page_size() {
    let wal_bytes = generate_real_wal(8192);
    verify_wal_bytes_roundtrip(&wal_bytes, 8192);
}
