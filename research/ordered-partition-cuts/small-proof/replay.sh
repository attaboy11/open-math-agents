#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
base=$(cd "$here/.." && pwd)
destination=${1:?Pass a writable directory for the persistent build}
mkdir -p "$destination"
destination=$(cd "$destination" && pwd)
compiler=$(command -v "${LEAN_BIN:-lean}")
"$compiler" --version | grep -F 'version 4.33.1'
export PARENT_DIR="$here/parents" SYMBOLIC_BUILD_DIR="$destination/symbolic"
bash "$base/replay-symbolic.sh"
python3 "$base/root/replay_lean.py" --lean "$compiler" --work "$destination/numeric" --jobs "${JOBS:-1}"
mkdir -p "$destination/final/OMAReductions"
cd "$destination/final"
export LEAN_PATH="$PWD:$destination/numeric:$SYMBOLIC_BUILD_DIR:${LEAN_PATH:?Set to the pinned compiled Mathlib environment}"
parent=OMAReductions/R_mo_515645_R1_H2_R1_H1_R1
test "$(git hash-object "$PARENT_DIR/$parent.lean")" = 1f0e368822a950829c775bc2d0c766a8f89f1d3b
cp "$PARENT_DIR/$parent.lean" "$parent.lean"
"$compiler" -j1 -o "$parent.olean" "$parent.lean"
for name in SectorCoverage Neighbors21 IncidenceTables Network21 FixedRank21 SectorMass MassBlocks MassReindex MassCombination MaskMassBalance ProposedStep CheckedRank21 ActualSmall; do
    cp "$here/$name.lean" .
    "$compiler" -j1 -o "$name.olean" "$name.lean"
done
cmp "$here/Result21.lean" "$destination/numeric/Result21.lean"
