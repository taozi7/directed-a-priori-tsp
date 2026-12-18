#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"
export MATHLIB_NO_CACHE_ON_UPDATE=1
lake --version
lake env lean --version
lake build Gap
lake env lean Audit.lean
lake env lean --run Replay.lean
lake env lean verification/CheckReferences.lean
lake env lean AllSizes.lean
