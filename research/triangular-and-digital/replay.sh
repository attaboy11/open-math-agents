#!/usr/bin/env bash
set -euo pipefail
# Run inside an environment with the matching Mathlib in LEAN_PATH.
base="$(cd "$(dirname "$0")" && pwd)"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
cp -R "$base"/{OMAStatements,OMAReductions} "$work/"
cp "$base"/triangular/{Range,Sharp,Optimal,Escape}.lean "$base"/digits/{Previous,Lift,Nines,Combined}.lean "$work/"
export LEAN_PATH="$work:${LEAN_PATH:?Export the Left to Solve Mathlib search path first}"
cd "$work"
compiler="${LEAN:-lean}"
"$compiler" --version | grep -F '4.33.1'
check() {
  "$compiler" -j1 -o "$1.olean" "$1.lean"
}
check OMAStatements/S_oeis_a239963
check OMAReductions/R_oeis_a239963_R1
check Range
check Sharp
check Optimal | tee checked1
diff -u "$base/triangular/optimal.log" checked1
check Escape | tee checked3
diff -u "$base/triangular/escape.log" checked3
check OMAStatements/S_oeis_a217157
check Previous
check Lift
check Nines
check Combined | tee checked2
diff -u "$base/digits/combined.log" checked2
python3 "$base/triangular/replay_orbits.py" | diff -u "$base/triangular/replay_orbits.txt" -
python3 "$base/digits/verify.py" | diff -u "$base/digits/verification.txt" -
echo 'All three Lean audits and independent arithmetic checks passed.'
