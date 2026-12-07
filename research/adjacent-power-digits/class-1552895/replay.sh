#!/usr/bin/env bash
set -euo pipefail
source_dir=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cd "$work"
compiler=$(command -v "${LEAN_BIN:-lean}")
"$compiler" --version | grep -F 'version 4.33.1'
export LEAN_PATH="$work:${LEAN_PATH:?Set to the compiled pinned Mathlib libraries}"
mkdir OMAStatements
cp "$source_dir/OMAStatements/S_oeis_a217157.lean" OMAStatements/
test "$(git hash-object OMAStatements/S_oeis_a217157.lean)" = 10763b5cad182195a7d524c3a500bf35799a0392
"$compiler" -j1 -o OMAStatements/S_oeis_a217157.olean OMAStatements/S_oeis_a217157.lean
for source in Cert AtMostTwelve FifthPower UniformBounds; do
    cp "$source_dir/$source.lean" .
    "$compiler" -j1 -o "$source.olean" "$source.lean"
done
