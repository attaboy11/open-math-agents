# Variable-gap search for a 33-point counterexample to ES(7)

We tested 59,243 distinct labeled orientation patterns of 33 points in general position. Every one contained a convex heptagon. The best primary count remained **one**, the same minimum already attained by the sixteen input drawings from the archived [Erdős 107 experiment](https://github.com/attaboy11/open-math-agents/tree/research/progress/research/erdos107-final). The independent maximum-convex-subset calculation found no convex subset of size eight or larger in our highlighted drawing.

| Stage | Proposed | Distinct new patterns | Exactly one heptagon | Exactly two | Minimum heptagons | Fewest hexagons among tested one-heptagon drawings |
|---|---:|---:|---:|---:|---:|---:|
| Horizontal moves and block displacements | 22,000 | 21,267 | 3,994 | 96 | 1 | 14,029 |
| Moves across the lines of a current heptagon, plus the first-stage moves | 45,000 | 37,976 | 4,153 | 79 | 1 | 13,908 |

The first stage moved individual points across lines of pairs of other points, resampled horizontal gaps between blocks, and moved several points together. The second stage also recovered a convex-seven witness from the exact chain count, displaced one of its points across the line of two of its other points, and tested coupled displacements. Search trajectories occasionally accepted a small increase in the heptagon count. Across both stages 21,687 tested moves destroyed the preceding drawing’s unique heptagon. Twelve of those produced a new sole heptagon on a different seven-point set.

We compared the complete 5,456-bit labeled triple-orientation vectors for exact equality, including the first stage when testing the second. Relabeling and reflection can still relate different vectors. Collinear configurations, repeated vectors, and proposals with no qualifying crossing contributed zero to the reported 59,243. Each finite search covered a sample of realizable configurations. Different packings of convex hexagons supply a secondary way to compare examples. The sixteen input drawings contain between 14,328 and 51,660 convex hexagons, so the winning drawing is inequivalent to those inputs even after relabeling.

## Independent check

For a smaller example, use `compact.points`. An affine feasibility computation followed by rounding reduced the horizontal coordinates to 0–960 and the vertical coordinates to absolute value at most 154,231. Exact comparisons certify that the compressed drawing has the same signs for all 5,456 triples as the search output. Run `python3 check.py compact.points` to reproduce its full convex-subset counts. The optional compression script uses NumPy and SciPy.

`directed.points` contains 33 exact integer coordinate pairs in label order, starting at zero. The independent checker found 22,870 convex quadrilaterals, 32,030 convex pentagons, 13,908 convex hexagons and one convex heptagon, with labels **10, 11, 12, 13, 14, 15, 32**. It checked all 5,456 triple determinants. The search counts a convex polygon as a pair of oppositely turning monotone chains with common endpoints. The independent checker uses the fact that a set in general position is in convex position exactly when all its four-element subsets are. It exhaustively extends each convex subset to obtain all counts and the unrestricted maximum.

## Replay

C++17 and Python 3 are sufficient. `inputs.txt` contains the original sixteen complete drawings. `inputs-with-elite.txt` appends the first-stage winner.

```sh
c++ -O3 -std=c++17 search.cpp -o run-search
./run-search inputs.txt primary 20261203 22000 160 generic - certified-types.bin
./run-search inputs-with-elite.txt directed 107773 45000 180 targeted certified-types.bin -
python3 check.py primary.points
python3 check.py directed.points
```

The binary file holds all first-stage orientation vectors for exact duplicate detection. The implementation uses signed 128-bit integer determinants at the recorded coordinate scale. Floating point selects some second-stage displacements and annealing decisions. The signs, equality of orientation patterns and polygon counts are checked in integer arithmetic. Python uses arbitrary-precision integer arithmetic in the independent check.
