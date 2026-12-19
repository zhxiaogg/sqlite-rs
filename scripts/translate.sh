#!/usr/bin/env bash
# Wrapper delegating to the canonical scoped regeneration script `ci/regen_aeneas.sh`.
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
exec "$REPO_ROOT/ci/regen_aeneas.sh" "$@"
