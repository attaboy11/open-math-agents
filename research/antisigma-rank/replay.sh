#!/usr/bin/env bash
set -euo pipefail
source_dir=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cd "$work"
for census in multiplicative additive; do
    c++ -O3 -std=c++17 "$source_dir/$census/census.cpp" -o "$census"
    "./$census" > "$census.txt"
    cmp "$source_dir/$census/census.txt" "$census.txt"
done
compiler=$(command -v "${LEAN_BIN:-lean}")
"$compiler" --version | grep -F 'version 4.33.1'
cp -r "$source_dir"/{OMAStatements,OMAReductions} .
export LEAN_PATH="$work:${LEAN_PATH:?Set to the compiled pinned Mathlib libraries}"
for name in OMAStatements/S_oeis_a231364 OMAReductions/R_oeis_a231364_R1 Cutoff SigmaCensus RankedCensus Audit Dyadic All Neighbors NeighborsAudit; do
    if [[ $name != */* ]]; then cp "$source_dir/$name.lean" .; fi
    "$compiler" -j1 -o "$name.olean" "$name.lean"
done
