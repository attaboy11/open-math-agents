#!/usr/bin/env bash
set -eu
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/.." && pwd)
compiler=$(command -v "${LEAN_BIN:-lean}")
"$compiler" --version | grep -F 'version 4.33.1'
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cd "$work"
cp -r "$root"/OMAStatements "$root"/OMAReductions .
export LEAN_PATH="$work:${LEAN_PATH:?Set this variable to the compiled pinned Mathlib libraries}"
build() {
    for source in "$@"; do
        module=$(basename "$source" .lean)
        cp "$source" "$module.lean"
        "$compiler" -j1 -o "$module.olean" "$module.lean"
    done
}
for module in OMAStatements/S_oeis_a231364 OMAReductions/R_oeis_a231364_R1; do
    "$compiler" -j1 -o "$module.olean" "$module.lean"
done
build "$root"/{Cutoff,SigmaCensus,RankedCensus,All,Neighbors}.lean
build "$root"/packed-ranks/{PackedComparison,PackedEvaluation,BandMask,BandRank}.lean
build "$root"/euler-stream/{EulerPent,EulerSigma,EulerCancel,EulerBridge,EulerLanes}.lean
build "$here"/{LocalCompute,LocalMask,HyperbolaWindow,HyperbolaClosed,HyperbolaTree,BenchPrefixRequested,WindowMask,FirstEight,Independent}.lean
python3 "$here/independent.py"
