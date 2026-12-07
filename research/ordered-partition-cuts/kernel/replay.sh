#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
network_dir=${NETWORK_DIR:?"Set NETWORK_DIR to the CutCurrent and NetworkExistence source directory"}
lean_bin=${LEAN_BIN:-lean}
"$lean_bin" --version | grep -F 'version 4.33.1'
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cd "$work"
export LEAN_PATH="$work:${LEAN_PATH:?Set pinned Mathlib and compiled parent bridge paths}"
for m in CutCurrent NetworkExistence; do
  cp "$network_dir/$m.lean" .
  "$lean_bin" -j1 -o "$m.olean" "$m.lean"
done
for m in IntervalCurrent ExactResidual SumResidual BipartiteSoundness RowScaling SupportExtension MaskSystem ScaleSystem; do
  cp "$here/$m.lean" .
  "$lean_bin" -j1 -o "$m.olean" "$m.lean"
done
cp "$here/AuditFlow.lean" .
"$lean_bin" -j1 AuditFlow.lean
