# A weighted six-center construction for Erdős 107

Every general-position drawing of this labeled 32-point order type acquires a convex heptagon upon adding any new general-position point. One integer realization attains exactly one. This covers a prescribed 32-point order type. The unrestricted claim about all 33-point sets remains open.

## Construction

The cluster sizes and hypotheses come from Baek and Balko, Definition 13, Lemma 14, and §6.1, pp. 13:10–13:12. The authors allow arbitrary six centers in general position with distinct x-coordinates. For center indices 0 through 5, their parameters are X_i = i and Y_i = 5 − i. If s_ij is the maximum size of a convex subset spanning the two extreme center indices i and j, then s_ij ≤ j − i + 1, giving X_i + Y_j ≤ 6 − s_ij. Taking cap/cup examples with capacities determined by these parameters gives the binomial sizes 1, 5, 10, 10, 5, 1. [Baek and Balko, SoCG 2025](https://doi.org/10.4230/LIPIcs.SoCG.2025.13)

Our six centers are (0,0), (1,2), (2,8), (3,13), (4,4), (5,1). Three lie strictly inside the hull triangle. None of the five possible splits by increasing y separates a lower group and an upper group with the required deep-below line conditions in this Cartesian frame. Each center occurs among the output points after multiplication by 1024. The generator checks all six forbidden cap/cup lengths before rotation, all three-cluster triangle orientations, and all two-cluster line-side conditions after rotation and placement. The test of deep-below splits concerns the displayed axes.

The integer coordinates are in [weighted.points](weighted.points). The convex subset counts of sizes four through seven are **20,720, 36,384, 22,548, 0**. This count vector differs from all 65 previously recorded 32-point backgrounds in [old-fingerprints.json](old-fingerprints.json), which have 24 distinct vectors. All 4,960 subsets of size 29 also differ from the previous archived 29-point obstruction by convex quadrilateral count. [Construction](construction.json) · [29-point comparison](comparison.json)

## Optimal extension

For these fixed coordinates, the 496 pair-lines divide the plane into 108,983 open cells. Counting across all of them gives a minimum of one convex heptagon in 4,551 cells and a maximum of 21,316. Adding (4006,7607) gives exactly one, on the zero-based indices 26,27,28,29,30,31,32. The added point has index 32. All counts in the 33-point example can be reproduced by enumerating convex subsets of the explicit drawing. [33-point coordinates](weighted33.points) · [Fixed-coordinate receipt](receipt.json) · [Cell histogram](histogram.json)

The order-type certificate uses 496 Boolean orientation signs relative to the added point and 32 sweep direction variables. Around each old point, the signs on rays folded into a half-plane can change at most once. The added point also cannot lie outside every oriented side of an old triangle. For every old convex hexagon the encoder forbids the new point from lying to the right of exactly one of its six counterclockwise edges, since that makes all seven vertices extreme. An independent encoder verified the complete clause multiset. The resulting 528-variable, 142,168-clause formula is unsatisfiable, with a replayable LRAT proof. The encoded conditions depend on the old triangle signs, so the lower bound applies to every realization, including mirror images by reflection. The cell counts and attaining coordinates are specific to the displayed realization. [SAT receipt](order-extension/receipt.json) · [Compressed LRAT proof](order-extension/proof.lrat.gz) · [Prior encoding and checker source](https://github.com/attaboy11/open-math-agents/tree/294af3155b5be731dea76f98f8b3102230daaee0/research/erdos107-eight-point-filter/ext-review)

## Reproduction

Run from this directory with Python 3.10+, a C++17 compiler, GMP C++ development headers and libraries, and the ASCII lrat-check checker. The first two scripts regenerate the coordinates, then the arrangement histogram and direct convex counts. The final script builds both encoders, checks the coordinates and hashes, and verifies the supplied proof.

```sh
python3 construct.py
python3 analyze.py
python3 core_compare.py
python3 order-extension/replay.py --lrat-check /path/to/lrat-check
```
