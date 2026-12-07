#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
base=Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
for case_number in 1 2 3 4; do
    python3 -B verify.py "$case_number" "reductions/$base.lean" \
        "proofs/$base.H$case_number.lean" > "$work/H$case_number.json"
    cmp "receipts/H$case_number-external.json" "$work/H$case_number.json"
    echo "H$case_number verified"
done
