#!/usr/bin/env bash
# Call with the path to a project containing the upstream pinned Mathlib.
set -eu
src=$(cd "$(dirname "$0")" && pwd)
project=$(cd "${1:?provide the pinned Lean project directory}" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp "$src"/*.lean "$work/"
cd "$project"
lake env bash -eu -c '
    cd "$1"
    export LEAN_PATH="$1:${LEAN_PATH:-}"
    lean --version
    for file in ResidueCertificate Eight JacobiObstruction JacobiFamilies ResidueFamily SquarefreeLimit FixedMenu Mersenne Residues EvenTwo Audit; do
        lean -o "$file.olean" "$file.lean"
    done
' replay "$work"
