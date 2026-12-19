#!/usr/bin/env bash
# Regenerates `proofs/Proofs/Generated/VsqliteCore.lean` from `crates/vsqlite-core`
# using pinned Charon + Aeneas.
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
TOOLCHAIN="${CHARON_RUST_TOOLCHAIN:-nightly-2026-11-25}"
TMP_DIR="$(mktemp -d)"
TMP_LLBC="$TMP_DIR/vsqlite_core.llbc"
trap 'rm -rf "$TMP_DIR"' EXIT

mkdir -p "$REPO_ROOT/proofs/Proofs/Generated"

echo "Extracting LLBC from crates/vsqlite-core with charon (toolchain: $TOOLCHAIN)..."
(
  cd "$REPO_ROOT/crates/vsqlite-core"
  RUSTUP_TOOLCHAIN="$TOOLCHAIN" charon cargo --preset=aeneas --dest-file "$TMP_LLBC"
)

echo "Translating LLBC to Lean 4 with aeneas..."
aeneas -backend lean \
  -dest "$REPO_ROOT/proofs/Proofs/Generated" \
  -use-lean-modules false \
  "$TMP_LLBC"

echo "Generated: proofs/Proofs/Generated/VsqliteCore.lean"
