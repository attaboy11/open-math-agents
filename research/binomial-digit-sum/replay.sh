#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
build="$(mktemp -d)"
trap 'rm -rf "$build"' EXIT
for program in check check_reverse; do
  "${CXX:-c++}" -O3 -std=c++17 -Wall -Wextra "$program.cpp" -lgmpxx -lgmp -o "$build/$program"
  "$build/$program"
done
