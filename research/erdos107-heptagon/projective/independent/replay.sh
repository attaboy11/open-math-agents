#!/usr/bin/env sh
set -eu
cd "$(dirname "$0")"
tmpdir=$(mktemp -d)
trap 'rm -rf "$tmpdir"' EXIT HUP INT TERM
c++ -O3 -std=c++17 -Wall -Wextra atlas.cpp -o "$tmpdir/atlas"
c++ -O3 -std=c++17 -Wall -Wextra sectors.cpp -o "$tmpdir/sectors"
"$tmpdir/atlas" > "$tmpdir/atlas-results.txt"
diff -u atlas-results.txt "$tmpdir/atlas-results.txt"
while read -r deletion chart; do
    "$tmpdir/sectors" "$deletion" "$chart"
done < "$tmpdir/atlas-results.txt" > "$tmpdir/sector-results.txt"
diff -u sector-results.txt "$tmpdir/sector-results.txt"
cat "$tmpdir/sector-results.txt"
