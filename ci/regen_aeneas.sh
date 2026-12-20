#!/usr/bin/env bash
# Reproducible Charon -> Aeneas regeneration script for `proofs/Proofs/Generated/VsqliteCore.lean`.
#
# Scoped explicitly via `--start-from` to the verified codec entrypoints in `crates/vsqlite-core`
# so unrelated `#[derive(Debug, PartialEq)]` impls and VFS/IO boilerplate do not introduce
# external `axiom` declarations into the generated Lean module.
#
# Usage:
#   ./ci/regen_aeneas.sh          # regenerate proofs/Proofs/Generated/VsqliteCore.lean in place
#   ./ci/regen_aeneas.sh --check  # regenerate into a temp dir and fail if it differs from committed output
#
# Pinned toolchain (see THREAT_MODEL.md & AGENTS.md):
#   - Rust nightly for Charon: nightly-2026-11-25 (override via CHARON_RUST_TOOLCHAIN)
#   - Aeneas commit:           ab0f2177190919e93e9ad19ede397c239ab229eb (lake-manifest.json)
#   - Lean 4:                  v4.36.0 (lean-toolchain)

set -euo pipefail

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
TOOLCHAIN="${CHARON_RUST_TOOLCHAIN:-nightly-2026-11-25}"
CHECK_ONLY=0

if [ "${1:-}" = "--check" ]; then
    CHECK_ONLY=1
elif [ -n "${1:-}" ]; then
    echo "Usage: $0 [--check]" >&2
    exit 2
fi

if ! command -v charon >/dev/null 2>&1; then
    echo "error: `charon` not found on PATH" >&2
    exit 1
fi
if ! command -v aeneas >/dev/null 2>&1; then
    echo "error: `aeneas` not found on PATH" >&2
    exit 1
fi

TMP_DIR="$(mktemp -d)"
TMP_LLBC="$TMP_DIR/vsqlite_core.llbc"
TMP_GEN="$TMP_DIR/gen"
trap 'rm -rf "$TMP_DIR"' EXIT

mkdir -p "$TMP_GEN" "$REPO_ROOT/proofs/Proofs/Generated"

echo "Extracting scoped LLBC from crates/vsqlite-core with charon (toolchain: $TOOLCHAIN)..."
(
  cd "$REPO_ROOT/crates/vsqlite-core"
  RUSTUP_TOOLCHAIN="$TOOLCHAIN" charon cargo --preset=aeneas \
    --start-from vsqlite_core::varint::decode_varint \
    --start-from vsqlite_core::varint::encode_varint \
    --start-from vsqlite_core::header::decode_header \
    --start-from vsqlite_core::header::encode_header \
    --start-from vsqlite_core::header::is_valid_header \
    --start-from vsqlite_core::header::is_valid_page_size \
    --start-from vsqlite_core::record::serial_type_content_size \
    --start-from vsqlite_core::record::integer_serial_type \
    --start-from vsqlite_core::record::decode_record \
    --start-from vsqlite_core::record::encode_record \
    --dest-file "$TMP_LLBC"
)

echo "Translating LLBC to Lean 4 with aeneas..."
aeneas -backend lean \
  -dest "$TMP_GEN" \
  -use-lean-modules false \
  "$TMP_LLBC"

TARGET="$REPO_ROOT/proofs/Proofs/Generated/VsqliteCore.lean"
FRESH="$TMP_GEN/VsqliteCore.lean"

if [ "$CHECK_ONLY" -eq 1 ]; then
    if ! diff -u "$TARGET" "$FRESH"; then
        echo "FAIL: proofs/Proofs/Generated/VsqliteCore.lean is out of date. Run ./ci/regen_aeneas.sh" >&2
        exit 1
    fi
    echo "OK: proofs/Proofs/Generated/VsqliteCore.lean is fresh (zero diff)."
else
    cp "$FRESH" "$TARGET"
    echo "Generated: proofs/Proofs/Generated/VsqliteCore.lean"
fi
