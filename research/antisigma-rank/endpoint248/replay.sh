#!/usr/bin/env bash
set -eu
source_dir=$(cd "$(dirname "$0")" && pwd)
original_root=$(cd "$source_dir/.." && pwd)
compiler=$(command -v "${LEAN_BIN:-lean}")
"$compiler" --version | grep -F 'version 4.33.1'
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cd "$work"
cp -r "$original_root"/OMAStatements "$original_root"/OMAReductions .
export LEAN_PATH="$work:${LEAN_PATH:?Set to the compiled pinned Mathlib libraries}"
for name in OMAStatements/S_oeis_a231364 OMAReductions/R_oeis_a231364_R1 Cutoff SigmaCensus Dyadic All Neighbors SegmentKernel PrimeGcd BatchPrime CachedEndpoint Region; do
    case "$name" in
        */*) ;;
        Cutoff|SigmaCensus|Dyadic|All|Neighbors) cp "$original_root/$name.lean" . ;;
        *) cp "$source_dir/$name.lean" . ;;
    esac
    "$compiler" -j1 -o "$name.olean" "$name.lean"
done
printf '%s\n' 'import Region' '#print axioms AntisigmaSearch.Endpoint.wantedInLast248' > AuditRegion.lean
"$compiler" -j1 AuditRegion.lean
python3 "$source_dir/independent.py"
