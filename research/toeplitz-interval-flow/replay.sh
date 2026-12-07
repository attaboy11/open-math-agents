#!/usr/bin/env bash
set -eu
folder=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cd "$work"
compiler=$(command -v "${LEAN_BIN:-lean}")
"$compiler" --version | grep -F 'version 4.33.1'
export LEAN_PATH="$work:${LEAN_PATH:?Set this to the pinned Mathlib libraries}"
cp -r "$folder/OMAStatements" .
cp "$folder"/{RowWitness,PathCapacity,BandFlow,RegisteredFlow}.lean .
mkdir OMAReductions
parent=OMAReductions/R_oeis_a085807_R1_H2_R1
case "${1:-fixture}" in
  fixture) cp "$folder/fixture/$parent.lean" "$parent.lean" ;;
  full) cp "$folder/OMAReductions/"*.lean OMAReductions/ ;;
  *) exit 2 ;;
esac
build() { "$compiler" -j1 -o "$1.olean" "$1.lean"; }
build OMAStatements/S_oeis_a085807
build RowWitness
build PathCapacity
build BandFlow
if [[ "${1:-fixture}" = full ]]; then build OMAReductions/R_oeis_a085807_R1; fi
build "$parent"
build RegisteredFlow
