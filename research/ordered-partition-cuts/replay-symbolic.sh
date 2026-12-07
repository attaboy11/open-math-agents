#!/usr/bin/env bash
# Supply LEAN_PATH for the pinned Mathlib checkout. Builds in a fresh directory.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
previous=${NETWORK_DIR:-"$here/../three-targets-dec03/ordered-partitions"}
compiler=${LEAN_BIN:-lean}
"$compiler" --version | grep -F 'version 4.33.1'
if [[ -n "${SYMBOLIC_BUILD_DIR:-}" ]]; then
    mkdir -p "$SYMBOLIC_BUILD_DIR"
    work=$(cd "$SYMBOLIC_BUILD_DIR" && pwd)
else
    work=$(mktemp -d)
    trap 'rm -rf "$work"' EXIT
fi
cd "$work"
export LEAN_PATH="$work:${LEAN_PATH:?Set LEAN_PATH to the compiled pinned Mathlib libraries}"
build() {
    local src=$1 name=$2
    cp "$src" "$name.lean"
    "$compiler" -j1 -o "$name.olean" "$name.lean"
}
while read -r mod blob; do
    mkdir -p "$(dirname "$mod")"
    if [[ -n "${PARENT_DIR:-}" ]]; then
        cp "$PARENT_DIR/$mod.lean" "$mod.lean"
    else
        curl -fsSL -H 'Accept: application/vnd.github.raw+json' \
          "https://api.github.com/repos/lefttosolve2/open-math-agents/git/blobs/$blob" -o "$mod.lean"
    fi
    [[ $(git hash-object "$mod.lean") == "$blob" ]]
    "$compiler" -j1 -o "$mod.olean" "$mod.lean"
done <<'PARENTS'
OMAStatements/S_mo_515645 00155e7109cabaa360f6a34f25994756e560668b
OMAReductions/R_mo_515645_R1 2648fd631694869ccb8e4461b25153b42e1cd4d9
OMAReductions/R_mo_515645_R1_H2_R1 bda6c8bb9886e9b6a7def085c2522baa5eda55aa
PARENTS
for name in CutCurrent NetworkExistence; do build "$previous/$name.lean" "$name"; done
while read -r dir modules; do
    for name in $modules; do build "$here/$dir/$name.lean" "$name"; done
done <<'MODULES'
ord CutIncidence CutLevels BooleanLevelEquiv NumericMask
bridge ListRows RegisteredRows RegisteredCuts RankFilter TwoRankCuts WeightedMasks MaskMass
kernel IntervalCurrent ExactResidual SumResidual BipartiteSoundness RowScaling SupportExtension MaskSystem ScaleSystem PositiveSystem
bridge SupportRestriction FullMaskEquivalence
root Packed21 Check21 Consequences21 MaskConnected
ord CheckerBits CheckerNeighbors
review MaskWeights CheckedWeights PairBudget
bridge Mass21
review AppliedWeights
MODULES
build "$here/bridge/Audit.lean" BridgeAudit
build "$here/kernel/AuditFlow.lean" FlowAudit
cat > FinalAudit.lean <<'AUDIT'
import PositiveSystem
import MaskConnected
import CheckerNeighbors
import AppliedWeights
import Consequences21
import ScaleSystem
#print axioms ElectricalFlow.SupportExtension.system_of_column_budget
#print axioms ElectricalFlow.SupportExtension.scale_system_iff
#print axioms MaskConnected.from_coarse
#print axioms Check21.sector_of_tree
#print axioms CutIncidence.MaskCode.foldBits_delete_sum
#print axioms CutIncidence.MaskCode.foldBits_insert_sum
#print axioms ReviewedMask.coarse_mass
#print axioms ReviewedMask.fine_mass
AUDIT
"$compiler" -j1 FinalAudit.lean
