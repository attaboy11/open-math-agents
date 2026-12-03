# Four-block extremal backgrounds for the convex-heptagon problem

We found **24 inequivalent 32-point order types**, each containing no convex heptagon. For every realization of any of these types, adjoining one general-position point anywhere produces a convex heptagon. The exact minimum possible over extensions of each type is one. Moreover, **no** resulting 33-point drawing can share a 31-point order type with the earlier compact drawing, even after relabeling and reflection. This places all 24 families outside its entire two-point replacement neighborhood.

We found no counterexample to Erdős–Szekeres. The results concern these order types. The unrestricted 33-point problem remains open.

## Construction and search

Each starting set consists of two 16-point blocks joined by the classical cups-and-caps construction. Each child has an independent six-point and ten-point subblock, in either order. The four subblocks have independently generated branching, vertical scales and tilts. The 24 seeded assemblies gave 23 distinct initial labeled sign patterns. We did not start from the previous compact drawing.

For each deformation, we chose three or four blocks, assigned each block its own horizontal or vertical velocity and an internal tilt, and moved all selected blocks simultaneously. We picked a step crossing one of the next determinant sign-change events. We kept the left-to-right label order. The search allowed deformations that break the initial separation between blocks. The general-position sign vectors contain all 4,960 labeled triple determinants.

| Search result | Count |
|---|---:|
| Proposed block motions | 26,000 |
| Absent qualifying event or failure of horizontal order | 798 |
| Repeated labeled sign vector | 2,916 |
| Newly scored general-position patterns | 22,286 |
| New patterns with no convex seven | 14,707 |
| New patterns with a convex seven | 7,579 |

The per-assembly retained state minimized its observed number of convex hexagons. All 24 resulting hexagon counts are distinct. They also differ from the counts of all 16 previously studied backgrounds and all 42 recorded heptagon-free deletion/chart cases of the two earlier drawings by @nobugchaos and @peimanbb-dotcom. We claim inequivalence only for these comparisons. A further test considered every generic horizontal projection. For 19 retained drawings, the directed implication graph is strongly connected in every chamber. Those actual drawings admit no Baek–Balko deep-below partition in any such projection. The other five passed at least one necessary cut condition. [Earlier configurations](https://github.com/attaboy11/open-math-agents/tree/8c3a0325e96de3103f7ed7473e64c6922e62d942/research/erdos107-final) · [Baek and Balko](https://doi.org/10.4230/LIPIcs.SoCG.2025.13)

## All possible placements

For each retained 32-point drawing we swept every open cell of the 496 old pair-lines, including unbounded cells. Each cell has a different vector of signs against the 496 lines. Old-point signs distinguish the 24 backgrounds. Across them, this gives **2,622,543 distinct labeled affine insertion cells**. The sweeps made 10,421,126 edge-side visits, which include repeated visits to cells. A separate full sign-vector count confirms all cell totals and finds **92,416 cells with exactly one heptagon**. Depending on the background, between 133 and 10,691 cells attain that minimum.

For each background, the receipts supply one explicit position attaining the minimum. We tested the resulting 33-point sets independently by the four-point criterion for convexity. In every case this verified exactly one convex heptagon, no convex eight, and no collinear triple.

The additional order-type certificate introduces signs of all triangles involving the new label. It imposes old-pivot half-turn constraints and signed triangle-area constraints. An insertion on the outside of exactly one edge of a convex old hexagon produces a convex seven. Forbidding all those placements yields an unsatisfiable formula. A separate program reconstructs the exact clause multiset, including checks on each of the 906,192 old six-subsets. CaDiCaL produced an LRAT refutation for each case, and the independent LRAT checker verified all 24. This transfers the lower bound to every realization of each retained order type. The explicit attaining coordinates establish sharpness for each type; other realizations need only obey the lower bound. [Geometric certificate method](https://github.com/attaboy11/open-math-agents/tree/f3e9fb0d251d04b97ffe01d356d937e9a3ab981a/research/erdos107-order-type-extensions)

## Separation from the compact drawing

Any 31-point subset of a 33-point insertion contains at least 30 of the fixed 32 points. We compared the convex quadrilateral and pentagon counts of every one of the 496 old 30-point subsets against all 5,456 possible 30-point subsets of the earlier compact drawing. All 64,948,224 subset-pair comparisons across the 24 backgrounds failed to match. These counts depend only on order type and are invariant under relabeling and reflection. The conclusion therefore holds for every insertion and every realization of the retained backgrounds.

## Replay

Use Python 3, C++17 and the GMP development headers. The disjointness calculation also needs NumPy. Python assertions must be enabled.

```sh
python3 make.py
c++ -O3 -std=c++17 backgrounds.cpp -o backgrounds
./backgrounds assemblies.txt 3891447 26000
c++ -O3 -std=c++17 sweep.cpp -lgmpxx -lgmp -o sweep
c++ -O3 -std=c++17 all_cells.cpp -lgmpxx -lgmp -o all_cells
c++ -O3 -std=c++17 distribution.cpp -lgmpxx -lgmp -o distribution
python3 screen.py
python3 histograms.py
python3 disjoint.py
python3 certify_types.py /path/to/lrat-check
python3 summary.py
```

The geometry programs adapt the credited earlier sweep and order-type checkers. To reproduce a projection check, compile `rotation.cpp` with C++17 and pass one 32-point file as its argument. [LRAT checker](https://github.com/marijnheule/drat-trim/blob/2e3b2dc0ecf938addbd779d42877b6ed69d9a985/lrat-check.c)
