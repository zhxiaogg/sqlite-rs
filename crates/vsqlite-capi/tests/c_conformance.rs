//! Real C conformance integration test:
//! 1. Builds the fresh `libvsqlite_capi` `cdylib` (`cargo build --lib -p vsqlite-capi`).
//! 2. Compiles `tests/c_api_test.c` with the host C compiler (`cc -Wall -Wextra -Werror`)
//!    against `include/vsqlite3.h` and links it against `libvsqlite_capi`.
//! 3. Runs the compiled C executable against a temporary SQLite3 `.db` file.
//! 4. Verifies the resulting `.db` file with upstream C `sqlite3` (`PRAGMA integrity_check == ok`
//!    and exact row contents).

use std::path::{Path, PathBuf};
use std::process::Command;

fn build_and_locate_cdylib_dir(manifest_dir: &Path) -> PathBuf {
    let workspace_root = manifest_dir
        .parent()
        .and_then(Path::parent)
        .expect("workspace root");

    let cargo = std::env::var_os("CARGO").unwrap_or_else(|| "cargo".into());
    let mut build_cmd = Command::new(cargo);
    build_cmd
        .current_dir(workspace_root)
        .args(["build", "--lib", "-p", "vsqlite-capi"]);
    if !cfg!(debug_assertions) {
        build_cmd.arg("--release");
    }
    let build_out = build_cmd.output().expect("failed to invoke `cargo build --lib`");
    assert!(
        build_out.status.success(),
        "cargo build --lib -p vsqlite-capi failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&build_out.stdout),
        String::from_utf8_lossy(&build_out.stderr)
    );

    let target_dir = std::env::var_os("CARGO_TARGET_DIR")
        .map(PathBuf::from)
        .unwrap_or_else(|| workspace_root.join("target"));
    let profile = if cfg!(debug_assertions) {
        "debug"
    } else {
        "release"
    };
    target_dir.join(profile)
}

fn find_sqlite3_cli() -> Option<PathBuf> {
    let usr_bin = Path::new("/usr/bin/sqlite3");
    if usr_bin.is_file() {
        return Some(usr_bin.to_path_buf());
    }
    if Command::new("sqlite3").arg("--version").output().is_ok() {
        return Some(PathBuf::from("sqlite3"));
    }
    None
}

#[test]
#[cfg_attr(miri, ignore)]
fn c_api_conformance_end_to_end() {
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let include_dir = manifest_dir.join("include");
    let c_src = manifest_dir.join("tests").join("c_api_test.c");
    let lib_dir = build_and_locate_cdylib_dir(&manifest_dir);

    let tmp_dir = std::env::temp_dir().join(format!(
        "vsqlite_capi_conformance_{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&tmp_dir);
    std::fs::create_dir_all(&tmp_dir).expect("create temp dir");

    let bin_path = tmp_dir.join("c_api_test");
    let db_path = tmp_dir.join("capi_test.db");

    // Compile the C conformance test against `vsqlite3.h` and `libvsqlite_capi`.
    let rpath_arg = format!("-Wl,-rpath,{}", lib_dir.display());
    let mut cc_cmd = Command::new("cc");
    cc_cmd
        .arg("-std=c11")
        .arg("-Wall")
        .arg("-Wextra")
        .arg("-Werror")
        .arg(format!("-I{}", include_dir.display()))
        .arg(&c_src)
        .arg(format!("-L{}", lib_dir.display()))
        .arg("-lvsqlite_capi")
        .arg(&rpath_arg)
        .arg("-lm")
        .arg("-o")
        .arg(&bin_path);

    let cc_out = cc_cmd.output().expect("failed to invoke `cc`");
    assert!(
        cc_out.status.success(),
        "C compilation failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&cc_out.stdout),
        String::from_utf8_lossy(&cc_out.stderr)
    );

    // Execute the compiled C binary.
    let run_out = Command::new(&bin_path)
        .arg(&db_path)
        .output()
        .expect("failed to run compiled c_api_test");
    assert!(
        run_out.status.success(),
        "c_api_test failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&run_out.stdout),
        String::from_utf8_lossy(&run_out.stderr)
    );

    // Verify the resulting `.db` file using upstream C `sqlite3`.
    let sqlite3 = find_sqlite3_cli().expect("sqlite3 CLI must be installed for conformance test");
    let ic_out = Command::new(&sqlite3)
        .arg(&db_path)
        .arg("PRAGMA integrity_check;")
        .output()
        .expect("failed to invoke sqlite3 PRAGMA integrity_check");
    assert!(
        ic_out.status.success(),
        "sqlite3 integrity_check failed: {}",
        String::from_utf8_lossy(&ic_out.stderr)
    );
    let ic_stdout = String::from_utf8_lossy(&ic_out.stdout).trim().to_string();
    assert_eq!(ic_stdout, "ok", "expected PRAGMA integrity_check == ok");

    // Cross-check exact rows persisted by our C-ABI shim using upstream C `sqlite3`.
    let rows_out = Command::new(&sqlite3)
        .arg(&db_path)
        .arg("SELECT id, name, balance, hex(avatar), coalesce(bio, 'NULL') FROM users ORDER BY id;")
        .output()
        .expect("failed to query rows via sqlite3");
    assert!(
        rows_out.status.success(),
        "sqlite3 SELECT failed: {}",
        String::from_utf8_lossy(&rows_out.stderr)
    );
    let rows_stdout = String::from_utf8_lossy(&rows_out.stdout).trim().to_string();
    assert_eq!(
        rows_stdout,
        "100|Alice|125.75|CAFEBABE|NULL\n200|Bob|-42.5||verified C-ABI"
    );

    let _ = std::fs::remove_dir_all(&tmp_dir);
}
