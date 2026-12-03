# Replaying the compact convex-heptagon certificates

Each case fixes the orientations of the core obtained by deleting the manifest’s zero-based labels from `compact.points`. The deleted positions name arbitrary new points. The proof shows that every 33-point set in general position containing that core order type contains a convex heptagon. A global sign reversal is covered by reflection.

Run the following from this directory with Python 3, a C++17 compiler and the external `lrat-check` program. To repeat both recorded LRAT checks, also supply `lrat-trim`.

```sh
python3 replay.py --lrat-check /path/to/lrat-check --lrat-trim /path/to/lrat-trim
```

An explicit archive path at the end selects a single case. `verified.jsonl` records the original independent replay of each archive. The tested external checker revisions are [drat-trim’s lrat-check](https://github.com/marijnheule/drat-trim/blob/2e3b2dc0ecf938addbd779d42877b6ed69d9a985/lrat-check.c) and [lrat-trim](https://github.com/arminbiere/lrat-trim/tree/423194927df747528d5b7364806b5b77b2660c12).

Each `cases/*.tar.xz` contains its trimmed DIMACS clauses, a fresh LRAT proof against those exact clause IDs, the source and proof hashes, and an origin for each retained geometric cut. Each origin records a clause index and point labels. Python and the two supplied C++ programs reconstruct the following necessary conditions under the assumption that no seven points are in convex position.

1. For each new point, `encode.cpp` regenerates the one-point conditions from the retained points. `verify_foundation.cpp` independently regenerates and compares the full clause multiset, using half-turn ray order, the signed area sum on a triangle, and visibility of exactly one edge of an old convex hexagon. The Python checker tests the retained foundation clauses for membership in that verified set after translating the variables into their own label block.
2. The new points can be relabeled in lexicographic order by their first 20 old-pair signs. Prefix-equality auxiliary variables witness the retained symmetry clauses. Core-only orientations are fixed integer signs. Every orientation containing a new point uses a variable indexed by its sorted triple, and odd label permutations reverse its sign.
3. For each other retained clause the checker falsifies its literals. Its origin must then exhibit a three-term determinant identity whose terms have the same strict sign, a four-term affine area identity with that property, or a seven-cycle that must be strictly convex. In the last case the verified old subsequence is convex and counterclockwise. Each new vertex is inserted at the unique old edge it sees from outside, with all remaining edges verified positive. The checker reconstructs each insertion and the final cyclic order. Orientations absent from the falsifying assignment are unknown and cannot justify a strict sign.
4. The independently checked LRAT contradiction now applies to this subset of justified clauses. The external programs must terminate with the expected exit codes and emit their respective full-line verification markers.

`package.py` builds the compact archives from raw certified discovery directories containing the original provenance, two successful dense-proof checker logs, and their `trim.cnf` and `trim.lrat`. Replay needs only the portable files here. All coordinates and determinant signs are checked with integer arithmetic. The geometric soundness argument above is written mathematics, and the SAT refutations use external checkers.
