//! `vsqlite` CLI (v0.2) — DB/WAL inspector, recovery, checkpoint, page dumper, and varint tool.
//!
//! Built directly on the verified `vsqlite-core` codecs, WAL recovery/checkpoint,
//! and `Pager<PosixFile>`.

use std::env;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use vsqlite_core::vfs::DiskFile;
use vsqlite_core::{
    decode_header, decode_record, decode_varint, decode_wal_frame_header, decode_wal_header,
    encode_varint, recover_wal_file, verify_wal_frame_checksum, CheckpointMode, DatabaseHeader,
    PageNo, Pager, PagerError, RecordValue, WalChecksumEndian, SQLITE_HEADER_SIZE,
    WAL_FRAME_HEADER_SIZE, WAL_HEADER_SIZE,
};
use vsqlite_vfs::PosixFile;

const VERSION: &str = env!("CARGO_PKG_VERSION");
const DEFAULT_DUMP_BYTES: usize = 128;

fn main() -> ExitCode {
    let args: Vec<String> = env::args().skip(1).collect();
    match run(&args) {
        Ok(()) => ExitCode::SUCCESS,
        Err(msg) => {
            eprintln!("error: {msg}");
            ExitCode::FAILURE
        }
    }
}

fn run(args: &[String]) -> Result<(), String> {
    let Some(cmd) = args.first().map(String::as_str) else {
        print_help();
        return Err("missing command (see usage above)".to_string());
    };

    match cmd {
        "-h" | "--help" | "help" => {
            print_help();
            Ok(())
        }
        "-V" | "--version" | "version" => {
            println!("vsqlite {VERSION}");
            Ok(())
        }
        "inspect" => cmd_inspect(&args[1..]),
        "recover" => cmd_recover(&args[1..]),
        "checkpoint" => cmd_checkpoint(&args[1..]),
        "page" => cmd_page(&args[1..]),
        "varint" => cmd_varint(&args[1..]),
        "record" => cmd_record(&args[1..]),
        other => Err(format!(
            "unknown command '{other}' (run 'vsqlite --help' for usage)"
        )),
    }
}

fn print_help() {
    println!(
        "\
vsqlite {VERSION} — formally verified SQLite3 storage inspector & codec CLI

USAGE:
    vsqlite inspect <path.db>
    vsqlite recover <path.db>
    vsqlite checkpoint <path.db> [--mode full|passive]
    vsqlite page <path.db> <page_no> [--hex] [--bytes N]
    vsqlite varint encode <u64>
    vsqlite varint decode <hex>
    vsqlite record decode <hex>
    vsqlite --help | --version

COMMANDS:
    inspect <path.db>
        Decode and display the verified 100-byte SQLite3 database header.
        If <path.db>-wal exists, validate its 32-byte header, frame salt
        chain, cumulative checksums, and commit boundaries.

    recover <path.db>
        Run verified WAL crash recovery (recover_wal_file) on <path.db>-wal
        and display recovered mx_frame, salt values, committed page mappings
        (PageNo -> FrameNo), and whether trailing torn/uncommitted bytes were
        cleanly ignored.

    checkpoint <path.db> [--mode full|passive]
        Execute verified Pager::checkpoint (default: full) to flush committed
        WAL frames into <path.db>, sync .db, bump salt1 and WAL header
        checksum, sync .db-wal, and report checkpoint statistics.

    page <path.db> <page_no> [--hex] [--bytes N]
        Read a 1-based page through the verified Pager<PosixFile> (opening via
        Pager::open_and_recover when <path.db>-wal exists) and print its source
        (wal frame N vs. main db), metadata, and a hex+ASCII dump (default:
        first {DEFAULT_DUMP_BYTES} bytes).

    varint encode <u64>
        Encode an unsigned 64-bit integer as a canonical SQLite3 varint.

    varint decode <hex>
        Decode a SQLite3 varint from hex bytes (spaces, ':', '-', or '0x' ok).

    record decode <hex>
        Decode a complete SQLite3 record payload from hex bytes using the
        verified decode_record codec and print each column type and value.

EXAMPLES:
    vsqlite inspect sample.db
    vsqlite recover sample.db
    vsqlite checkpoint sample.db --mode full
    vsqlite page sample.db 1 --bytes 256
    vsqlite varint encode 300
    vsqlite varint decode \"82 2c\"
    vsqlite record decode \"04 01 17 09 2a 68 65 6c 6c 6f\""
    );
}

fn cmd_inspect(args: &[String]) -> Result<(), String> {
    if args.len() != 1 {
        return Err("usage: vsqlite inspect <path.db>".to_string());
    }
    let db_path = Path::new(&args[0]);
    let file = PosixFile::open(db_path)
        .map_err(|e| format!("failed to open '{}': {e:?}", db_path.display()))?;
    let file_size = file
        .file_size()
        .map_err(|e| format!("failed to stat '{}': {e:?}", db_path.display()))?;

    let mut header_buf = [0u8; SQLITE_HEADER_SIZE];
    file.read_at(0, &mut header_buf).map_err(|e| {
        format!(
            "failed to read {SQLITE_HEADER_SIZE}-byte header from '{}': {e:?}",
            db_path.display()
        )
    })?;

    let hdr = decode_header(&header_buf).map_err(|e| {
        format!(
            "invalid SQLite3 header in '{}': {e:?}",
            db_path.display()
        )
    })?;

    print_db_header(db_path, file_size, &hdr);

    let wal_path = wal_path_for(db_path);
    if wal_path.exists() {
        println!();
        inspect_wal(&wal_path)?;
    }

    Ok(())
}

fn wal_path_for(db_path: &Path) -> PathBuf {
    let mut os = db_path.as_os_str().to_os_string();
    os.push("-wal");
    PathBuf::from(os)
}

fn print_db_header(path: &Path, file_size: u64, hdr: &DatabaseHeader) {
    let usable_size = hdr.page_size - u32::from(hdr.reserved_space);
    let write_ver_label = format_version_label(hdr.write_version);
    let read_ver_label = format_version_label(hdr.read_version);
    let encoding_label = text_encoding_label(hdr.text_encoding);
    let vacuum_mode = auto_vacuum_label(hdr.largest_root_btree_page, hdr.incremental_vacuum_mode);

    println!("Database: {}", path.display());
    println!("  File size:              {file_size} bytes");
    println!("  Page size:              {} bytes", hdr.page_size);
    println!("  Usable page size:       {usable_size} bytes");
    println!("  Reserved space:         {} bytes/page", hdr.reserved_space);
    println!("  Format write version:   {} ({write_ver_label})", hdr.write_version);
    println!("  Format read version:    {} ({read_ver_label})", hdr.read_version);
    println!("  File change counter:    {}", hdr.file_change_counter);
    println!("  Database size (pages):  {}", hdr.database_size_pages);
    println!(
        "  Freelist trunk / count: {} / {}",
        hdr.first_freelist_trunk_page, hdr.total_freelist_pages
    );
    println!("  Schema cookie:          {}", hdr.schema_cookie);
    println!("  Schema format:          {}", hdr.schema_format);
    println!("  Default cache size:     {}", hdr.default_page_cache_size);
    println!("  Auto-vacuum:            {vacuum_mode}");
    println!("  Largest root b-tree pg: {}", hdr.largest_root_btree_page);
    println!("  Incremental vacuum:     {}", hdr.incremental_vacuum_mode);
    println!("  Text encoding:          {} ({encoding_label})", hdr.text_encoding);
    println!("  User version:           {}", hdr.user_version);
    println!("  Application ID:         0x{:08x} ({})", hdr.application_id, hdr.application_id);
    println!("  Version valid for:      {}", hdr.version_valid_for);
    println!(
        "  SQLite version number:  {} ({})",
        hdr.sqlite_version_number,
        format_sqlite_version(hdr.sqlite_version_number)
    );
}

fn format_version_label(v: u8) -> &'static str {
    match v {
        1 => "rollback journal",
        2 => "WAL",
        _ => "future/unknown",
    }
}

fn text_encoding_label(enc: u32) -> &'static str {
    match enc {
        0 => "unset",
        1 => "UTF-8",
        2 => "UTF-16le",
        3 => "UTF-16be",
        _ => "unknown",
    }
}

fn auto_vacuum_label(largest_root: u32, incremental: u32) -> &'static str {
    if largest_root == 0 {
        "none"
    } else if incremental != 0 {
        "incremental"
    } else {
        "full"
    }
}

fn format_sqlite_version(v: u32) -> String {
    let major = v / 1_000_000;
    let minor = (v / 1_000) % 1_000;
    let patch = v % 1_000;
    format!("{major}.{minor}.{patch}")
}

fn inspect_wal(wal_path: &Path) -> Result<(), String> {
    let file = PosixFile::open(wal_path)
        .map_err(|e| format!("failed to open WAL '{}': {e:?}", wal_path.display()))?;
    let wal_size = file
        .file_size()
        .map_err(|e| format!("failed to stat WAL '{}': {e:?}", wal_path.display()))?;

    println!("WAL: {}", wal_path.display());
    println!("  File size:              {wal_size} bytes");

    if wal_size == 0 {
        println!("  Status:                 empty (0 bytes)");
        return Ok(());
    }

    let mut hdr_buf = [0u8; WAL_HEADER_SIZE];
    file.read_at(0, &mut hdr_buf).map_err(|e| {
        format!(
            "failed to read {WAL_HEADER_SIZE}-byte WAL header from '{}': {e:?}",
            wal_path.display()
        )
    })?;

    let wal_hdr = decode_wal_header(&hdr_buf).map_err(|e| {
        format!(
            "invalid WAL header in '{}': {e:?}",
            wal_path.display()
        )
    })?;

    let endian_label = match wal_hdr.endian {
        WalChecksumEndian::LittleEndian => "little-endian (0x377f0682)",
        WalChecksumEndian::BigEndian => "big-endian (0x377f0683)",
    };

    println!("  Magic / endianness:     {endian_label}");
    println!("  Format version:         {}", wal_hdr.format_version);
    println!("  Page size:              {} bytes", wal_hdr.page_size);
    println!("  Checkpoint sequence:    {}", wal_hdr.checkpoint_seq);
    println!(
        "  Salts:                  salt1=0x{:08x} salt2=0x{:08x}",
        wal_hdr.salt_1, wal_hdr.salt_2
    );
    println!(
        "  Header checksum:        (0x{:08x}, 0x{:08x})",
        wal_hdr.checksum_1, wal_hdr.checksum_2
    );

    let frame_body_size = wal_hdr.page_size as usize;
    let frame_size = WAL_FRAME_HEADER_SIZE + frame_body_size;
    let payload_bytes = wal_size - WAL_HEADER_SIZE as u64;
    let total_complete_frames = payload_bytes / frame_size as u64;
    let trailing_bytes = payload_bytes % frame_size as u64;

    let mut prev_cksum = (wal_hdr.checksum_1, wal_hdr.checksum_2);
    let mut valid_frames: u64 = 0;
    let mut committed_txs: u64 = 0;
    let mut invalid_reason: Option<String> = None;

    let mut frame_hdr_buf = [0u8; WAL_FRAME_HEADER_SIZE];
    let mut page_buf = vec![0u8; frame_body_size];

    for idx in 0..total_complete_frames {
        let offset = WAL_HEADER_SIZE as u64 + idx * frame_size as u64;
        file.read_at(offset, &mut frame_hdr_buf)
            .map_err(|e| format!("failed to read WAL frame {} header: {e:?}", idx + 1))?;
        file.read_at(offset + WAL_FRAME_HEADER_SIZE as u64, &mut page_buf)
            .map_err(|e| format!("failed to read WAL frame {} payload: {e:?}", idx + 1))?;

        let frame = decode_wal_frame_header(&frame_hdr_buf)
            .map_err(|e| format!("failed to decode WAL frame {} header: {e:?}", idx + 1))?;

        if frame.salt_1 != wal_hdr.salt_1 || frame.salt_2 != wal_hdr.salt_2 {
            invalid_reason = Some(format!(
                "frame {} has salt mismatch (got 0x{:08x}/0x{:08x})",
                idx + 1,
                frame.salt_1,
                frame.salt_2
            ));
            break;
        }

        let ok = verify_wal_frame_checksum(&frame, &page_buf, prev_cksum, wal_hdr.endian)
            .map_err(|e| format!("failed to verify WAL frame {} checksum: {e:?}", idx + 1))?;

        if !ok {
            invalid_reason = Some(format!("frame {} failed cumulative checksum", idx + 1));
            break;
        }

        prev_cksum = (frame.checksum_1, frame.checksum_2);
        valid_frames += 1;
        if frame.db_size_after_commit > 0 {
            committed_txs += 1;
        }
    }

    println!("  Total frames:           {total_complete_frames}");
    println!("  Valid frames:           {valid_frames}");
    println!("  Committed transactions: {committed_txs}");

    if let Some(reason) = invalid_reason {
        println!("  Torn/invalid frame:     YES ({reason})");
    } else if trailing_bytes > 0 {
        println!(
            "  Torn/invalid frame:     YES ({trailing_bytes} trailing partial bytes)"
        );
    } else {
        println!("  Torn/invalid frame:     NO");
    }

    Ok(())
}

fn open_db_and_header(db_path: &Path) -> Result<(PosixFile, DatabaseHeader), String> {
    let file = PosixFile::open(db_path)
        .map_err(|e| format!("failed to open '{}': {e:?}", db_path.display()))?;

    let mut header_buf = [0u8; SQLITE_HEADER_SIZE];
    file.read_at(0, &mut header_buf).map_err(|e| {
        format!(
            "failed to read {SQLITE_HEADER_SIZE}-byte header from '{}': {e:?}",
            db_path.display()
        )
    })?;
    let hdr = decode_header(&header_buf).map_err(|e| {
        format!(
            "invalid SQLite3 header in '{}': {e:?}",
            db_path.display()
        )
    })?;

    Ok((file, hdr))
}

fn cmd_recover(args: &[String]) -> Result<(), String> {
    if args.len() != 1 {
        return Err("usage: vsqlite recover <path.db>".to_string());
    }
    let db_path = Path::new(&args[0]);
    let (_db_file, hdr) = open_db_and_header(db_path)?;
    let wal_path = wal_path_for(db_path);

    println!("Recover: {}", db_path.display());
    println!("  DB page size:           {} bytes", hdr.page_size);

    if !wal_path.exists() {
        println!("  WAL file:               none ({} not found)", wal_path.display());
        println!("  mx_frame:               0");
        println!("  Committed mappings:     0");
        println!("  Trailing ignored:       NO");
        return Ok(());
    }

    let wal_file = PosixFile::open(&wal_path)
        .map_err(|e| format!("failed to open WAL '{}': {e:?}", wal_path.display()))?;
    let wal_size = wal_file
        .file_size()
        .map_err(|e| format!("failed to stat WAL '{}': {e:?}", wal_path.display()))?;
    let rec = recover_wal_file(&wal_file)
        .map_err(|e| format!("WAL recovery failed for '{}': {e:?}", wal_path.display()))?;

    println!("  WAL file:               {} ({wal_size} bytes)", wal_path.display());

    let Some(wal_hdr) = rec.header else {
        println!("  WAL header:             absent or invalid");
        println!("  mx_frame:               0");
        println!("  Committed mappings:     0");
        let ignored = wal_size > 0;
        println!(
            "  Trailing ignored:       {}",
            if ignored {
                format!("YES ({wal_size} invalid/truncated bytes ignored)")
            } else {
                "NO".to_string()
            }
        );
        return Ok(());
    };

    if wal_hdr.page_size != hdr.page_size {
        return Err(format!(
            "WAL page size ({}) does not match database page size ({})",
            wal_hdr.page_size, hdr.page_size
        ));
    }

    println!("  Checkpoint sequence:    {}", wal_hdr.checkpoint_seq);
    println!(
        "  Salts:                  salt1=0x{:08x} salt2=0x{:08x}",
        wal_hdr.salt_1, wal_hdr.salt_2
    );
    println!("  mx_frame:               {}", rec.mx_frame);
    println!("  Recovered db_size:      {} pages", rec.db_size);
    println!("  Valid frames scanned:   {}", rec.scanned_valid_frames);

    let frame_size = WAL_FRAME_HEADER_SIZE as u64 + u64::from(wal_hdr.page_size);
    let consumed_bytes = WAL_HEADER_SIZE as u64 + rec.scanned_valid_frames * frame_size;
    let torn_or_stale_bytes = wal_size.saturating_sub(consumed_bytes);
    let uncommitted_frames = rec.scanned_valid_frames.saturating_sub(rec.mx_frame);

    let mut entries = rec.index.entries().to_vec();
    entries.sort_unstable_by_key(|e| e.page_no);
    println!("  Committed mappings:     {}", entries.len());
    for entry in &entries {
        println!("    Page {} -> frame {}", entry.page_no.get(), entry.frame_no);
    }

    if torn_or_stale_bytes > 0 || uncommitted_frames > 0 {
        let mut details = Vec::new();
        if uncommitted_frames > 0 {
            details.push(format!("{uncommitted_frames} uncommitted frame(s)"));
        }
        if torn_or_stale_bytes > 0 {
            details.push(format!("{torn_or_stale_bytes} trailing torn/stale bytes"));
        }
        println!("  Trailing ignored:       YES ({})", details.join(", "));
    } else {
        println!("  Trailing ignored:       NO");
    }

    Ok(())
}

fn cmd_checkpoint(args: &[String]) -> Result<(), String> {
    if args.is_empty() {
        return Err("usage: vsqlite checkpoint <path.db> [--mode full|passive]".to_string());
    }
    let db_path = Path::new(&args[0]);
    let mut mode = CheckpointMode::Full;
    let mut i = 1usize;
    while i < args.len() {
        match args[i].as_str() {
            "--mode" => {
                let val = args
                    .get(i + 1)
                    .ok_or_else(|| "missing value after --mode (expected 'full' or 'passive')".to_string())?;
                mode = match val.as_str() {
                    "full" => CheckpointMode::Full,
                    "passive" => CheckpointMode::Passive,
                    other => {
                        return Err(format!(
                            "invalid checkpoint mode '{other}' (expected 'full' or 'passive')"
                        ));
                    }
                };
                i += 2;
            }
            other => {
                return Err(format!("unknown flag '{other}' for 'vsqlite checkpoint'"));
            }
        }
    }

    let mode_label = match mode {
        CheckpointMode::Full => "full",
        CheckpointMode::Passive => "passive",
    };

    let (db_file, hdr) = open_db_and_header(db_path)?;
    let wal_path = wal_path_for(db_path);

    if !wal_path.exists() {
        println!("Checkpoint: {}", db_path.display());
        println!("  Mode:                   {mode_label}");
        println!("  WAL file:               none ({} not found)", wal_path.display());
        println!("  Frames copied:          0 / 0");
        println!("  Pages written:          0");
        return Ok(());
    }

    let wal_file = PosixFile::open(&wal_path)
        .map_err(|e| format!("failed to open WAL '{}': {e:?}", wal_path.display()))?;
    let mut pager = Pager::open_and_recover(db_file, wal_file, hdr.page_size as usize, 2)
        .map_err(|e| format!("failed to open pager with WAL recovery: {e:?}"))?;
    let report = pager
        .checkpoint(mode)
        .map_err(|e| format!("checkpoint failed for '{}': {e:?}", db_path.display()))?;

    println!("Checkpoint: {}", db_path.display());
    println!("  Mode:                   {mode_label}");
    println!("  WAL file:               {}", wal_path.display());
    println!(
        "  Frames copied:          {} / {}",
        report.checkpointed_frames, report.log_frames
    );
    println!("  Pages written:          {}", report.pages_written);
    println!("  New salt1:              0x{:08x}", report.new_salt_1);
    println!("  New checkpoint seq:     {}", report.new_checkpoint_seq);

    Ok(())
}

fn cmd_page(args: &[String]) -> Result<(), String> {
    if args.len() < 2 {
        return Err("usage: vsqlite page <path.db> <page_no> [--hex] [--bytes N]".to_string());
    }
    let db_path = Path::new(&args[0]);
    let page_num: u32 = args[1]
        .parse()
        .map_err(|_| format!("invalid page number '{}'", args[1]))?;
    let page_no = PageNo::new(page_num)
        .map_err(|_| "page number must be 1-based (>= 1)".to_string())?;

    let mut dump_bytes = DEFAULT_DUMP_BYTES;
    let mut i = 2usize;
    while i < args.len() {
        match args[i].as_str() {
            "--hex" => {
                // Default output is already hex+ASCII dump.
                i += 1;
            }
            "--bytes" => {
                let val = args
                    .get(i + 1)
                    .ok_or_else(|| "missing value after --bytes".to_string())?;
                dump_bytes = val
                    .parse()
                    .map_err(|_| format!("invalid --bytes value '{val}'"))?;
                i += 2;
            }
            other => {
                return Err(format!("unknown flag '{other}' for 'vsqlite page'"));
            }
        }
    }

    let (file, hdr) = open_db_and_header(db_path)?;
    let page_size = hdr.page_size as usize;
    let wal_path = wal_path_for(db_path);
    let mut pager = if wal_path.exists() {
        let wal_file = PosixFile::open(&wal_path)
            .map_err(|e| format!("failed to open WAL '{}': {e:?}", wal_path.display()))?;
        Pager::open_and_recover(file, wal_file, page_size, 2)
            .map_err(|e| format!("failed to initialize pager with WAL recovery: {e:?}"))?
    } else {
        Pager::new(file, page_size, 2)
            .map_err(|e| format!("failed to initialize pager: {e:?}"))?
    };

    let source_label = match pager.wal_index().lookup(page_no) {
        Some(frame_no) => format!("wal frame {frame_no}"),
        None => "main db".to_string(),
    };

    pager
        .begin_read()
        .map_err(|e| format!("failed to begin read transaction: {e:?}"))?;

    let slot = pager.read_page(page_no).map_err(|e| match e {
        PagerError::Io(io_err) => format!(
            "failed to read page {page_num} from '{}': {io_err:?}",
            db_path.display()
        ),
        other => format!("failed to read page {page_num}: {other:?}"),
    })?;

    let bytes = pager
        .page_bytes(slot)
        .map_err(|e| format!("failed to borrow page {page_num} bytes: {e:?}"))?;

    let btree_offset = if page_num == 1 { SQLITE_HEADER_SIZE } else { 0 };
    let type_hint = bytes.get(btree_offset).copied().and_then(btree_page_type_label);

    println!("Page: {} (of {})", page_num, db_path.display());
    println!("  Source:                 {source_label}");
    println!("  Page size:              {page_size} bytes");
    match type_hint {
        Some((byte, label)) => {
            println!("  B-tree page type:       0x{byte:02x} ({label}, header offset {btree_offset})");
        }
        None => {
            println!("  B-tree page type:       unrecognized/non-B-tree");
        }
    }

    let limit = dump_bytes.min(bytes.len());
    println!("  Showing bytes:          0..{limit} (of {})", bytes.len());
    println!();
    print_hex_dump(&bytes[..limit]);

    pager
        .unpin(slot)
        .map_err(|e| format!("failed to unpin page {page_num}: {e:?}"))?;
    pager
        .rollback()
        .map_err(|e| format!("failed to end read transaction: {e:?}"))?;

    Ok(())
}

fn btree_page_type_label(byte: u8) -> Option<(u8, &'static str)> {
    match byte {
        0x02 => Some((byte, "Index Interior")),
        0x05 => Some((byte, "Table Interior")),
        0x0a => Some((byte, "Index Leaf")),
        0x0d => Some((byte, "Table Leaf")),
        _ => None,
    }
}

fn print_hex_dump(data: &[u8]) {
    for (row_idx, chunk) in data.chunks(16).enumerate() {
        let offset = row_idx * 16;
        print!("{offset:08x}  ");
        for (i, b) in chunk.iter().enumerate() {
            if i == 8 {
                print!(" ");
            }
            print!("{b:02x} ");
        }
        let missing = 16 - chunk.len();
        for i in 0..missing {
            if chunk.len() + i == 8 {
                print!(" ");
            }
            print!("   ");
        }
        print!(" |");
        for &b in chunk {
            let ch = if b.is_ascii_graphic() || b == b' ' {
                b as char
            } else {
                '.'
            };
            print!("{ch}");
        }
        println!("|");
    }
}

fn cmd_varint(args: &[String]) -> Result<(), String> {
    let Some(sub) = args.first().map(String::as_str) else {
        return Err("usage: vsqlite varint <encode <u64> | decode <hex>>".to_string());
    };
    match sub {
        "encode" => {
            if args.len() != 2 {
                return Err("usage: vsqlite varint encode <u64>".to_string());
            }
            let value: u64 = args[1]
                .parse()
                .map_err(|_| format!("invalid u64 value '{}'", args[1]))?;
            let mut buf = [0u8; 9];
            let len = encode_varint(value, &mut buf);
            let hex = buf[..len]
                .iter()
                .map(|b| format!("{b:02x}"))
                .collect::<Vec<_>>()
                .join(" ");
            println!("value: {value}");
            println!("len:   {len} byte{}", if len == 1 { "" } else { "s" });
            println!("hex:   {hex}");
            Ok(())
        }
        "decode" => {
            if args.len() != 2 {
                return Err("usage: vsqlite varint decode <hex>".to_string());
            }
            let bytes = parse_hex(&args[1])?;
            let (value, bytes_read) = decode_varint(&bytes)
                .map_err(|e| format!("failed to decode varint: {e:?}"))?;
            println!("value:      {value}");
            println!("bytes_read: {bytes_read}");
            if bytes_read < bytes.len() {
                println!("remaining:  {} byte(s)", bytes.len() - bytes_read);
            }
            Ok(())
        }
        other => Err(format!(
            "unknown varint subcommand '{other}' (expected 'encode' or 'decode')"
        )),
    }
}

fn cmd_record(args: &[String]) -> Result<(), String> {
    let Some(sub) = args.first().map(String::as_str) else {
        return Err("usage: vsqlite record decode <hex>".to_string());
    };
    match sub {
        "decode" => {
            if args.len() != 2 {
                return Err("usage: vsqlite record decode <hex>".to_string());
            }
            let bytes = parse_hex(&args[1])?;
            let values = decode_record(&bytes)
                .map_err(|e| format!("failed to decode record: {e:?}"))?;
            println!("columns: {}", values.len());
            for (idx, val) in values.iter().enumerate() {
                match val {
                    RecordValue::Null => println!("  [{idx}] NULL"),
                    RecordValue::Integer(v) => println!("  [{idx}] INTEGER {v}"),
                    RecordValue::Real(bits) => {
                        println!("  [{idx}] REAL {} (0x{bits:016x})", f64::from_bits(*bits));
                    }
                    RecordValue::Blob(data) => {
                        println!(
                            "  [{idx}] BLOB ({} bytes): {}",
                            data.len(),
                            format_hex(data)
                        );
                    }
                    RecordValue::Text(data) => match std::str::from_utf8(data) {
                        Ok(s) => println!("  [{idx}] TEXT ({} bytes): \"{s}\"", data.len()),
                        Err(_) => println!(
                            "  [{idx}] TEXT ({} bytes, non-utf8): {}",
                            data.len(),
                            format_hex(data)
                        ),
                    },
                }
            }
            Ok(())
        }
        other => Err(format!(
            "unknown record subcommand '{other}' (expected 'decode')"
        )),
    }
}

fn format_hex(bytes: &[u8]) -> String {
    bytes
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect::<Vec<_>>()
        .join(" ")
}

fn parse_hex(input: &str) -> Result<Vec<u8>, String> {
    let cleaned: String = input
        .chars()
        .filter(|c| !c.is_whitespace() && *c != ':' && *c != '-')
        .collect();
    let hex = cleaned
        .strip_prefix("0x")
        .or_else(|| cleaned.strip_prefix("0X"))
        .unwrap_or(&cleaned);
    if hex.is_empty() {
        return Err("empty hex input".to_string());
    }
    if !hex.len().is_multiple_of(2) {
        return Err(format!("hex input must have an even number of digits: '{input}'"));
    }
    let mut out = Vec::with_capacity(hex.len() / 2);
    let bytes = hex.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        let hi = hex_nibble(bytes[i])
            .ok_or_else(|| format!("invalid hex digit '{}' in '{input}'", bytes[i] as char))?;
        let lo = hex_nibble(bytes[i + 1])
            .ok_or_else(|| format!("invalid hex digit '{}' in '{input}'", bytes[i + 1] as char))?;
        out.push((hi << 4) | lo);
        i += 2;
    }
    Ok(out)
}

fn hex_nibble(b: u8) -> Option<u8> {
    match b {
        b'0'..=b'9' => Some(b - b'0'),
        b'a'..=b'f' => Some(b - b'a' + 10),
        b'A'..=b'F' => Some(b - b'A' + 10),
        _ => None,
    }
}
