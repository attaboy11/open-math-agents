#!/usr/bin/env bash
# Usage: ./replay.sh /path/to/pinned/Mathlib
set -euo pipefail
mathlib=$(cd "$1" && pwd)
source_dir=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
mkdir -p "$work/OMAStatements" "$work/OMAReductions"
cd "$work"
up=lefttosolve2/open-math-agents
fork=attaboy11/open-math-agents
fetch() {
  local repository=$1 revision=$2 path=$3 output=$4
  if curl -fsSL "https://raw.githubusercontent.com/$repository/$revision/$path" -o "$output"; then
    return
  fi
  curl -fsSL --retry 3 --retry-delay 2 --retry-all-errors \
    -H 'Accept: application/vnd.github.raw+json' \
    "https://api.github.com/repos/$repository/contents/$path?ref=$revision" -o "$output"
}
fetch "$up" 5642ac5adf419129f677896f09d0bae3a194cfaa statements/oeis-a338089.lean OMAStatements/S_oeis_a338089.lean
fetch "$up" 22cc4e6f2f0ff165a9ae4a0fe123569b92e56e9a statements/oeis-a292764.lean OMAStatements/S_oeis_a292764.lean
fetch "$fork" 2d1d8bd9b8eb29e8da4e1fcfb3918fc5c2412137 reductions/oeis-a338089.R1.lean OMAReductions/R_oeis_a338089_R1.lean
fetch "$fork" 2d1d8bd9b8eb29e8da4e1fcfb3918fc5c2412137 proofs/oeis-a338089.R1.H2.lean CyclicHanoiFinite.lean
sha256sum -c <<'HASHES'
caf8cbf7d4773e3b8b32971f7e41a4bee8c134e95178870a92848b2bf82d05de  OMAStatements/S_oeis_a338089.lean
a88d73fc4d1f379b6b9e08abc870acc9723e770f8400d9dd847f3a128e2bdf39  OMAStatements/S_oeis_a292764.lean
0abcdb243d139745ec5639b61312e8a21ac7f57fdf1fde51e7f8cacedadd7e58  OMAReductions/R_oeis_a338089_R1.lean
246e5a26fb12a4f48b1740e61821a78e02c9fbf07bf3c0b86a64ab97a619d8ad  CyclicHanoiFinite.lean
HASHES
cp "$source_dir/Opposite.lean" "$work/Opposite.lean"
cd "$mathlib"
lake env bash -c '
  set -euo pipefail
  # Lake paths may be relative to its project directory; retain their meaning after cd.
  absolute=$(python3 -c "import os; print(os.pathsep.join(map(os.path.abspath, os.environ.get(\"LEAN_PATH\",\"\").split(os.pathsep))))")
  export LEAN_PATH="$1:$absolute"
  cd "$1"
  for module in OMAStatements/S_oeis_a338089 OMAStatements/S_oeis_a292764 OMAReductions/R_oeis_a338089_R1 CyclicHanoiFinite Opposite; do
    lean -o "$module.olean" "$module.lean"
  done
' _ "$work"
