#!/usr/bin/env bash
# Anti-cheating verification audit script for sqlite-rs (inspired by Google's Anneal).
#
# Checks:
#   1. Rejects forbidden Lean 4 constructs in specs/ and proofs/:
#      sorry, admit, axiom, native_decide, bv_decide, @[implemented_by], @[extern]
#   2. Rejects `unsafe` inside crates/vsqlite-core/ and verifies #![forbid(unsafe_code)].
#   3. Runs `cargo test --workspace`.
#   4. Runs `lake build` when Lean 4 / Lake is installed (fails if Lean build fails).
#   5. Audits every VSqlite.Proofs.* / VSqlite.Specs.* declaration's transitive
#      axioms after a successful build, allowing only propext, Classical.choice,
#      and Quot.sound.
#   6. Runs `./ci/regen_aeneas.sh --check` whenever `charon` and `aeneas` are on PATH
#      (or fails if `REQUIRE_AENEAS_CHECK=1` and either binary is missing), then emits
#      a structured Verification Receipt.

set -euo pipefail

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$REPO_ROOT"

FAILURES=0
LEAN_AUDIT_STATUS="PASS"
RUST_UNSAFE_STATUS="PASS"
CARGO_TEST_STATUS="PASS"
LAKE_BUILD_STATUS="SKIPPED"
AXIOM_AUDIT_STATUS="SKIPPED"
AXIOM_AUDIT_SUMMARY="not run (Lean build did not pass)"
AENEAS_STATUS="NOT_INSTALLED"

echo "============================================================"
echo "  sqlite-rs Anti-Cheating Verification Audit"
echo "============================================================"

# ------------------------------------------------------------
# 1. Lean 4 Anti-Cheating Static Audit (specs/ and proofs/)
# ------------------------------------------------------------
echo "[1/4] Auditing Lean 4 files in specs/ and proofs/..."
if ! python3 - "$REPO_ROOT" <<'PYEOF'
import os
import re
import sys

root = sys.argv[1]
target_dirs = [os.path.join(root, "specs"), os.path.join(root, "proofs")]

def strip_lean_comments_and_strings(src: str) -> str:
    """Replace Lean comments (-- ..., nested /- ... -/) and string literals with spaces,
    preserving newlines so line numbers remain exact."""
    out = []
    i = 0
    n = len(src)
    block_depth = 0
    in_line_comment = False
    in_string = False

    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""

        if in_line_comment:
            if ch == "\n":
                in_line_comment = False
                out.append("\n")
            else:
                out.append(" ")
            i += 1
        elif block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                out.append("  ")
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                out.append("  ")
                i += 2
            elif ch == "\n":
                out.append("\n")
                i += 1
            else:
                out.append(" ")
                i += 1
        elif in_string:
            if ch == "\\" and i + 1 < n:
                out.append(" " if nxt != "\n" else " \n")
                i += 2
            elif ch == '"':
                in_string = False
                out.append(" ")
                i += 1
            elif ch == "\n":
                out.append("\n")
                i += 1
            else:
                out.append(" ")
                i += 1
        else:
            if ch == "-" and nxt == "-":
                in_line_comment = True
                out.append("  ")
                i += 2
            elif ch == "/" and nxt == "-":
                block_depth = 1
                out.append("  ")
                i += 2
            elif ch == '"':
                in_string = True
                out.append(" ")
                i += 1
            else:
                out.append(ch)
                i += 1
    return "".join(out)

patterns = [
    ("sorry", re.compile(r"\bsorry\b")),
    ("admit", re.compile(r"\badmit\b")),
    ("axiom", re.compile(r"\baxiom\b")),
    ("native_decide", re.compile(r"\bnative_decide\b")),
    ("bv_decide", re.compile(r"\bbv_decide\b")),
    ("@[implemented_by]", re.compile(r"@\[[^\]]*\bimplemented_by\b")),
    ("@[extern]", re.compile(r"@\[[^\]]*\bextern\b")),
]

violations = []
file_count = 0

for d in target_dirs:
    if not os.path.isdir(d):
        continue
    for dirpath, _, filenames in os.walk(d):
        for fn in sorted(filenames):
            if not fn.endswith(".lean"):
                continue
            file_count += 1
            path = os.path.join(dirpath, fn)
            rel = os.path.relpath(path, root)
            with open(path, "r", encoding="utf-8") as f:
                raw = f.read()
            cleaned = strip_lean_comments_and_strings(raw)
            for name, pat in patterns:
                for m in pat.finditer(cleaned):
                    line_no = cleaned.count("\n", 0, m.start()) + 1
                    line_txt = raw.splitlines()[line_no - 1].strip()
                    violations.append((rel, line_no, name, line_txt))

print(f"  Scanned {file_count} Lean file(s).")
if violations:
    for rel, line_no, name, line_txt in violations:
        print(f"  FAIL: Forbidden Lean construct '{name}' at {rel}:{line_no}: {line_txt}")
    sys.exit(1)
print("  OK: 0 forbidden Lean constructs found.")
PYEOF
then
    LEAN_AUDIT_STATUS="FAIL"
    FAILURES=$((FAILURES + 1))
fi

# ------------------------------------------------------------
# 2. Rust Unsafe Audit (crates/vsqlite-core/)
# ------------------------------------------------------------
echo "[2/4] Auditing safe Rust boundary in crates/vsqlite-core/..."
if ! python3 - "$REPO_ROOT" <<'PYEOF'
import os
import re
import sys

root = sys.argv[1]
core_dir = os.path.join(root, "crates", "vsqlite-core")
lib_rs = os.path.join(core_dir, "src", "lib.rs")

def strip_rust_comments_and_strings(src: str) -> str:
    out = []
    i = 0
    n = len(src)
    block_depth = 0
    in_line_comment = False
    in_string = False

    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""

        if in_line_comment:
            if ch == "\n":
                in_line_comment = False
                out.append("\n")
            else:
                out.append(" ")
            i += 1
        elif block_depth > 0:
            if ch == "/" and nxt == "*":
                block_depth += 1
                out.append("  ")
                i += 2
            elif ch == "*" and nxt == "/":
                block_depth -= 1
                out.append("  ")
                i += 2
            elif ch == "\n":
                out.append("\n")
                i += 1
            else:
                out.append(" ")
                i += 1
        elif in_string:
            if ch == "\\" and i + 1 < n:
                out.append(" " if nxt != "\n" else " \n")
                i += 2
            elif ch == '"':
                in_string = False
                out.append(" ")
                i += 1
            elif ch == "\n":
                out.append("\n")
                i += 1
            else:
                out.append(" ")
                i += 1
        else:
            if ch == "/" and nxt == "/":
                in_line_comment = True
                out.append("  ")
                i += 2
            elif ch == "/" and nxt == "*":
                block_depth = 1
                out.append("  ")
                i += 2
            elif ch == '"':
                in_string = True
                out.append(" ")
                i += 1
            else:
                out.append(ch)
                i += 1
    return "".join(out)

if not os.path.isfile(lib_rs):
    print("  FAIL: crates/vsqlite-core/src/lib.rs not found.")
    sys.exit(1)

with open(lib_rs, "r", encoding="utf-8") as f:
    lib_src = strip_rust_comments_and_strings(f.read())

if not re.search(r"#!\[\s*forbid\s*\(\s*unsafe_code\s*\)\s*\]", lib_src):
    print("  FAIL: crates/vsqlite-core/src/lib.rs is missing `#![forbid(unsafe_code)]`.")
    sys.exit(1)

unsafe_pat = re.compile(r"\bunsafe\b")
violations = []
file_count = 0

for dirpath, _, filenames in os.walk(core_dir):
    for fn in sorted(filenames):
        if not fn.endswith(".rs"):
            continue
        file_count += 1
        path = os.path.join(dirpath, fn)
        rel = os.path.relpath(path, root)
        with open(path, "r", encoding="utf-8") as f:
            raw = f.read()
        cleaned = strip_rust_comments_and_strings(raw)
        for m in unsafe_pat.finditer(cleaned):
            line_no = cleaned.count("\n", 0, m.start()) + 1
            line_txt = raw.splitlines()[line_no - 1].strip()
            violations.append((rel, line_no, line_txt))

print(f"  Scanned {file_count} Rust file(s); `#![forbid(unsafe_code)]` verified.")
if violations:
    for rel, line_no, line_txt in violations:
        print(f"  FAIL: Forbidden `unsafe` in {rel}:{line_no}: {line_txt}")
    sys.exit(1)
print("  OK: 0 `unsafe` occurrences in crates/vsqlite-core/.")
PYEOF
then
    RUST_UNSAFE_STATUS="FAIL"
    FAILURES=$((FAILURES + 1))
fi

# ------------------------------------------------------------
# 3. Rust Workspace Tests
# ------------------------------------------------------------
echo "[3/4] Running cargo test --workspace..."
if cargo test --workspace; then
    CARGO_TEST_STATUS="PASS"
else
    CARGO_TEST_STATUS="FAIL"
    FAILURES=$((FAILURES + 1))
fi

# ------------------------------------------------------------
# 4. Lean 4 Build, Kernel-Only Axiom Audit & Aeneas Availability
# ------------------------------------------------------------
echo "[4/4] Checking Lean 4 build, axiom dependencies & translation toolchain..."
LEAN_VERSION="not installed"
if command -v lake >/dev/null 2>&1 && [ -f "$REPO_ROOT/lakefile.toml" ]; then
    LEAN_VERSION="$(lean --version 2>&1 | head -n 1 || echo "unknown")"
    if lake build; then
        LAKE_BUILD_STATUS="PASS"
        echo "Running kernel-only transitive axiom audit..."
        if AXIOM_AUDIT_OUTPUT="$(lake env lean "$REPO_ROOT/ci/check_axioms.lean" 2>&1)"; then
            printf '%s\n' "$AXIOM_AUDIT_OUTPUT"
            AXIOM_AUDIT_SUMMARY="$(printf '%s\n' "$AXIOM_AUDIT_OUTPUT" | grep -E '^AXIOM_AUDIT: [1-9][0-9]* declarations checked, 0 non-standard axioms$' | sed 's/^AXIOM_AUDIT: //' || true)"
            if [ -n "$AXIOM_AUDIT_SUMMARY" ]; then
                AXIOM_AUDIT_STATUS="PASS"
            else
                AXIOM_AUDIT_STATUS="FAIL"
                AXIOM_AUDIT_SUMMARY="missing or malformed audit summary"
                echo "  FAIL: Axiom checker did not produce a valid, non-empty audit summary."
                FAILURES=$((FAILURES + 1))
            fi
        else
            printf '%s\n' "$AXIOM_AUDIT_OUTPUT"
            AXIOM_AUDIT_STATUS="FAIL"
            AXIOM_AUDIT_SUMMARY="non-standard axioms or checker error (see diagnostics above)"
            echo "  FAIL: Kernel-only axiom audit failed."
            FAILURES=$((FAILURES + 1))
        fi
    else
        LAKE_BUILD_STATUS="FAIL"
        AXIOM_AUDIT_STATUS="SKIPPED"
        AXIOM_AUDIT_SUMMARY="not run (Lean build failed)"
        FAILURES=$((FAILURES + 1))
    fi
else
    LAKE_BUILD_STATUS="SKIPPED (lake or lakefile.toml not present)"
    AXIOM_AUDIT_STATUS="SKIPPED (lake or lakefile.toml not present)"
    AXIOM_AUDIT_SUMMARY="not run (lake or lakefile.toml not present)"
fi

if command -v charon >/dev/null 2>&1 && command -v aeneas >/dev/null 2>&1; then
    echo "Running Aeneas translation freshness check (./ci/regen_aeneas.sh --check)..."
    if "$REPO_ROOT/ci/regen_aeneas.sh" --check; then
        AENEAS_STATUS="PASS (fresh, zero diff)"
    else
        AENEAS_STATUS="FAIL (stale generated Lean output)"
        FAILURES=$((FAILURES + 1))
    fi
elif [ "${REQUIRE_AENEAS_CHECK:-0}" = "1" ]; then
    echo "  FAIL: REQUIRE_AENEAS_CHECK=1 but charon and/or aeneas not found on PATH." >&2
    AENEAS_STATUS="FAIL (REQUIRE_AENEAS_CHECK=1 but charon/aeneas not installed)"
    FAILURES=$((FAILURES + 1))
else
    AENEAS_STATUS="NOT_INSTALLED (skipped; set REQUIRE_AENEAS_CHECK=1 or install charon+aeneas to enforce)"
fi

# ------------------------------------------------------------
# Verification Receipt
# ------------------------------------------------------------
GIT_SHA="$(git rev-parse --short HEAD 2>/dev/null || echo "uncommitted")"
GIT_BRANCH="$(git symbolic-ref --short HEAD 2>/dev/null || git rev-parse --abbrev-ref HEAD 2>/dev/null || echo "unknown")"
RUSTC_VER="$(rustc --version 2>&1 | head -n 1 || echo "unknown")"
TIMESTAMP="$(date -u +"%Y-%m-%dT%H:%M:%SZ")"

echo ""
echo "============================================================"
echo "  VERIFICATION RECEIPT"
echo "============================================================"
echo "Timestamp (UTC)      : $TIMESTAMP"
echo "Git Branch / Commit  : $GIT_BRANCH ($GIT_SHA)"
echo "Rust Toolchain       : $RUSTC_VER"
echo "Lean Toolchain       : $LEAN_VERSION"
echo "Lean Anti-Cheat Gate : $LEAN_AUDIT_STATUS"
echo "Rust Safe-Core Gate  : $RUST_UNSAFE_STATUS"
echo "Cargo Test Gate      : $CARGO_TEST_STATUS"
echo "Lean Build Gate      : $LAKE_BUILD_STATUS"
echo "Lean Axiom Gate      : $AXIOM_AUDIT_STATUS ($AXIOM_AUDIT_SUMMARY)"
echo "Charon/Aeneas Status : $AENEAS_STATUS"
echo "Overall Result       : $([ "$FAILURES" -eq 0 ] && echo "PASS" || echo "FAIL ($FAILURES gate(s) failed)")"
echo "============================================================"

exit "$FAILURES"
