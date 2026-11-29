# A 33-point integer configuration with exactly one convex heptagon

Take the 32 points $(i,Y_i)$ from `tree-1` with labels $i=0,\ldots,31$, and add point 32 at $(10,156)$. The heights in label order are

```
0 5 11 11 18 24 40 44 49 55 155 159 164 170 177 185
-175 -167 -160 -154 -149 -145 -45 -39 -34 -30 -14 -8 -1 -1 5 10
```

Exactly one seven-point subset is in strictly convex position. Its counterclockwise labels are **10, 11, 12, 13, 14, 15, 32**. The points have no collinear triple. The direct verifier evaluates all 5,456 triple determinants in arbitrary-precision arithmetic, constructs the convex hull of each of the 4,272,048 seven-point subsets, and lists every subset whose hull has seven vertices. `integer.json` supplies the coordinates and `integer-direct-receipt.json` supplies the count. The other 26 points may lie anywhere relative to a tested subset. Erdős #107 asks for zero convex heptagons in a 33-point counterexample.

The same count and labels hold when the added point is $(10,155+t)$ for any real $0<t<229/20$, including the eleven integer choices $t=1,\ldots,11$. The direction is vertical and no two old points share an abscissa. The first old pair-line above the pivot on this ray passes through labels 11 and 31 at vertical distance $229/20$. Until that crossing all triple signs are constant. `audit_splits.py` checks the endpoint by exact rational arithmetic over all relevant pairs.

## Searching near every old point

`neighbors.cpp` constructs the hulls of all old six-subsets, recording the two neighbors of each vertex of each convex hexagon in counterclockwise order. The separately verified input seeds contain no convex heptagon. A sufficiently close perturbation of an old point $p$ can make a convex seven only with an old convex hexagon containing $p$. Otherwise replacing the new point by $p$ would give a convex seven among the old points. For a convex hexagon containing $p$, the new point must be on the exterior side of exactly one of the two incident oriented edges. All four other supporting edges retain their strict interior-side sign. Exactly one visible edge adds the new point to the hull without burying any old vertex.

The 31 lines from $p$ through every other old point cut the possible directions into 62 open angular sectors. In each sector `split.py` tests the sum of its two primitive boundary rays. The perturbation vector divided by $1+\max_{i<j}|(P_j-P_i)\times d|$ preserves every old pair-line sign at $p$ that was nonzero. All 1,984 sectors per seed were tested. For each of the eight tree seeds and eight mutation seeds this gives a rational 33rd point with just one heptagon. The sibling whole-plane insertion screen independently rules out zero for every one of these fixed seeds, making one the exact insertion minimum for each.

## Reproduction

From this directory, with a C++17 compiler, GMP development headers and Python 3 available, run

```sh
c++ -O3 -std=c++17 -fsanitize=undefined direct.cpp -lgmpxx -lgmp -o direct
python direct.py integer.json
python split.py ../seeds.json ../mutations.json
python audit_splits.py
```

`split-receipt.json` gives per-pivot minima and an explicit minimizing point for each seed. `all-direct-receipt.json` gives every unique witness found by the independent direct verifier in those sixteen configurations. Coordinates of an added point are stored as homogeneous integers `[X,Y,Z]` representing $(X/Z,Y/Z)$.
