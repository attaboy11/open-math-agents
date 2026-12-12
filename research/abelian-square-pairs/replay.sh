#!/usr/bin/env bash
# Run with a Lean 4.33.1 binary and the matching Mathlib build in LEAN_PATH.
# From the pinned Lake project: lake env bash /absolute/path/to/replay.sh
set -euo pipefail
cd "$(dirname "$0")"
lean_bin="${LEAN:-lean}"
"$lean_bin" --version | grep -F 'version 4.33.1'
export LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}"
for file in OMAStatements/S_oeis_a268084 OMAReductions/R_oeis_a268084_R1 OMAReductions/R_oeis_a268084_R1_H2_R1
do
  "$lean_bin" -j1 -o "$file.olean" "$file.lean"
done
tmpfile="GridReplay$$.lean"
trap 'rm -f "$tmpfile"' EXIT
cp reductions/oeis-a268084.R1.H2.R1.H2.R1.lean "$tmpfile"
cat >> "$tmpfile" <<'GUARD'
example : _root_.OMA.R_oeis_a268084_R1_H2_R1_H2_R1.H1 → _root_.OMA.R_oeis_a268084_R1_H2_R1_H2_R1.H2 → _root_.OMA.R_oeis_a268084_R1_H2_R1.H2 := _root_.OMA.R_oeis_a268084_R1_H2_R1_H2_R1.main
#print axioms OMA.R_oeis_a268084_R1_H2_R1_H2_R1.main
GUARD
for file in PairBounds.lean "$tmpfile" FamilyGeometry.lean
do
  log=$("$lean_bin" -j1 "$file") || { printf '%s\n' "$log"; exit 1; }
  printf '%s\n' "$log"
  grep -q 'depends on axioms' <<<"$log"
  if grep -E 'depends on axioms' <<<"$log" | grep -vE '\[(propext, )?(Classical.choice, )?Quot.sound\]$'; then exit 1; fi
done
