# Moving one point of the compact 33-point drawing

Every general-position placement obtained by moving one labeled point of the December 3 drawing contains a convex heptagon. Its original coordinates attain exactly one. We allowed the mobile point to move anywhere in the real affine plane, including past any fixed point in x-order. There are seven substantive deletions: moving one of the other 26 labels preserves the original heptagon on labels 10, 11, 12, 13, 14, 15 and 32. [Coordinates](compact.points) · [Exact input and background counts](fingerprints/receipt.json)

| Mobile label | Convex hexagons among the 32 fixed points | Cells giving exactly one heptagon | Largest heptagon count in a cell |
|---:|---:|---:|---:|
| 10 | 13,196 | 395 | 9,862 |
| 11 | 12,750 | 1,445 | 9,862 |
| 12 | 10,408 | 174 | 7,400 |
| 13 | 10,227 | 164 | 7,056 |
| 14 | 10,633 | 201 | 7,358 |
| 15 | 10,756 | 426 | 7,527 |
| 32 | 10,413 | 177 | 7,401 |

Each row ranges over 109,336 open cells. The seven 32-point backgrounds have distinct convex-subset counts from one another and from the 58 archived background/chart entries compared in the [fingerprint audit](fingerprints/README.md). Each row concerns one particular fixed 32-point drawing. [Sweep results](receipt.json) · [Full cell-count distributions](distribution.json)

## Why the plane sweep is exhaustive

1. The 496 lines through pairs of fixed points divide the plane into cells. Each sign of an orientation containing the mobile point is constant on a cell. Points on the lines violate general position. Each open cell is incident to a line edge, including unbounded cells. Sweeping both sides of every edge covers them all.
2. The sorted input has distinct x-coordinates, so every pair-line has equation ax+by+c=0 with b>0. Substitution into a second line gives an exact rational x-coordinate at a crossing. The program orders these rationals by cross multiplication with arbitrary-precision integers, sweeps from minus infinity, groups equal crossings, and includes both unbounded intervals. Every pair of nonparallel lines meets at a point recorded on every incident line.
3. A general-position subset is convex exactly when all of its four-point subsets are convex, as follows from planar Carathéodory. The first program enumerates all fixed convex hexagons and checks there is no fixed convex heptagon in each of the seven deletions. An exterior point extends a convex hexagon to seven vertices exactly when it is outside a single supporting edge: two or more visible edges put a common old vertex inside the expanded hull. For every open edge-side probe the program finds a hexagon with exactly one visible edge.
4. For each deletion there are 107,879 ordinary intersections, 32 intersections of 31 lines, and a single parallel pair. A line arrangement with m lines has 1+m+∑(k−1) open cells, summing over finite intersections of multiplicity k. This gives 109,336 cells and 434,492 incident edge-side probes in each deletion. The seven arrangements total 765,352 cells and 3,041,444 probes.
5. A second traversal records the number of extended hexagons, updating it only when an incident supporting line changes sign. The 496-bit vector of line-side signs identifies a cell exactly, since each intersection of specified open half-planes is convex. Duplicate visits to the same cell must give the same count. The number of distinct vectors agrees with the incidence formula. A separate four-point subset enumeration checks the counts at three actual coordinates for every deletion, including the original drawing.

The geometry code adapts the earlier pair-line sweep to arbitrary distinct abscissas and adds multiplicity counts, full per-cell heptagon counts, and an independent check of 21 integer placements. [Earlier sweep source](https://github.com/attaboy11/open-math-agents/blob/0c411bc45711787f297a1eeec12fd8497405432d/research/erdos107-final/insertion/sweep.cpp)

## Reproduce

Run from this directory with Python 3, a C++17 compiler and the GMP C++ development library. Each command creates a temporary executable. The first writes the independent coverage receipt. The second verifies exact cell totals against it and writes the full distribution.

```sh
python3 replay.py --out receipt.json
python3 count_cells.py
python3 fingerprints/check.py compact.points fingerprints/references.json fingerprints/receipt.json
```
