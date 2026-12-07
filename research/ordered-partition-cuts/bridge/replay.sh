#!/usr/bin/env bash
# Requires Lean 4.33.1 with the registry's pinned Mathlib on LEAN_PATH.
# Runs in a new temporary directory. A local registry-source directory is optional.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
cut_dir=${CUT_DIR:-"$here/../ord"}
kernel_dir=${KERNEL_DIR:-"$here/../kernel"}
src_dir=${PARENT_DIR:-}
lean_bin=${LEAN_BIN:-lean}
"$lean_bin" --version | grep -F 'version 4.33.1'
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
cd "$out"
export LEAN_PATH="$out:${LEAN_PATH:?Set LEAN_PATH to the pinned Mathlib library path}"
while read -r module blob; do
  mkdir -p "$(dirname "$module")"
  if [[ -n "$src_dir" ]]; then
    cp "$src_dir/$module.lean" "$module.lean"
  else
    curl -fsSL -H 'Accept: application/vnd.github.raw+json' \
      "https://api.github.com/repos/lefttosolve2/open-math-agents/git/blobs/$blob" -o "$module.lean"
  fi
  [[ $(git hash-object "$module.lean") == "$blob" ]]
  "$lean_bin" -j2 -o "$module.olean" "$module.lean"
done <<'BLOBS'
OMAStatements/S_mo_515645 00155e7109cabaa360f6a34f25994756e560668b
OMAReductions/R_mo_515645_R1 2648fd631694869ccb8e4461b25153b42e1cd4d9
OMAReductions/R_mo_515645_R1_H2_R1 bda6c8bb9886e9b6a7def085c2522baa5eda55aa
BLOBS
for module in CutIncidence CutLevels BooleanLevelEquiv; do
  cp "$cut_dir/$module.lean" .
  "$lean_bin" -j2 -o "$module.olean" "$module.lean"
done
for module in ListRows RegisteredRows RegisteredCuts RankFilter TwoRankCuts WeightedMasks MaskMass; do
  cp "$here/$module.lean" .
  "$lean_bin" -j2 -o "$module.olean" "$module.lean"
done
for module in SupportExtension MaskSystem; do
  cp "$kernel_dir/$module.lean" .
  "$lean_bin" -j2 -o "$module.olean" "$module.lean"
done
for module in SupportRestriction FullMaskEquivalence; do
  cp "$here/$module.lean" .
  "$lean_bin" -j2 -o "$module.olean" "$module.lean"
done
cp "$here/Audit.lean" .
"$lean_bin" -j2 Audit.lean

if [[ ${WITH_MASS21:-0} == 1 ]]; then
  number_dir=${NUMBER_DIR:-"$here/../root"}
  review_dir=${REVIEW_DIR:-"$here/../review"}
  for path in "$number_dir/Packed21.lean" "$number_dir/Check21.lean" "$cut_dir/NumericMask.lean"       "$review_dir/MaskWeights.lean" "$here/Mass21.lean"; do
    name=$(basename "$path" .lean)
    cp "$path" .
    "$lean_bin" -j2 -o "$name.olean" "$name.lean"
  done
fi
