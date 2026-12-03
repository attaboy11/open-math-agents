# Two arbitrary new points on 31-point backgrounds

Each ZIP under `certs/` removes the two original zero-based labels in its filename. The remaining 31 points may undergo any motion preserving their triple signs, and the two new points may be placed anywhere, in general position. Every such 33-point drawing contains a convex heptagon. This directory covers 181 pairs consisting of a vertex of the original sole heptagon and one point outside it. The companion two-point and three-point certificates handle the remaining exceptional cases, including the cross pair (13,20).

For each new point, orientations relative to two old points satisfy the radial-order, signed-area and convex-hexagon constraints in the one-point proof. Orientations involving both new points additionally satisfy the Grassmann–Plücker identity at a common vertex and the signed-area identity on four points. For convexity clauses, start with an old convex polygon and insert the new points in an explicitly checked order, each time to the right of exactly one counterclockwise edge and to the left of the others. This gives seven vertices in convex position. The two new labels can be exchanged, so their first twenty pair-sign bits may be ordered lexicographically. All premises allow every horizontal placement of the new points.

Every archive contains a trimmed geometric contradiction, its LRAT proof, and the retained geometric reasons. Its replay verifies the old-point foundation independently, validates each extra geometric reason, checks that every trimmed premise occurs among the validated constraints, then runs the LRAT checker. The replay uses only standard Python and the named C++ and LRAT executables. The generation run also verified each trimmed LRAT proof with lrat-trim, an independent implementation.

From the parent directory, with C++17 and the LRAT verifier available, run

```sh
c++ -O3 -std=c++17 encode.cpp -o encode
c++ -O3 -std=c++17 independent.cpp -o independent
python3 broad/replay.py --lrat-check /path/to/lrat-check broad/certs/*.zip
python3 broad/manifest.py > /tmp/heptagon-cross-pairs.json
```

The general SAT proof methodology and geometry checks are adapted from the [previous four-point extension certificate](https://github.com/attaboy11/open-math-agents/tree/f3e9fb0d251d04b97ffe01d356d937e9a3ab981a/research/erdos107-order-type-extensions). For the external Boolean checkers, see [drat-trim](https://github.com/marijnheule/drat-trim/blob/2e3b2dc0ecf938addbd779d42877b6ed69d9a985/lrat-check.c) and [lrat-trim](https://github.com/arminbiere/lrat-trim/tree/423194927df747528d5b7364806b5b77b2660c12).
