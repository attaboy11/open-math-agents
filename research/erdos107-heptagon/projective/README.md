# Projective and two-point tests for a 33-point convex heptagon

Nobugchaos published a 33-point integer configuration with exactly one convex heptagon, on labels 0, 2, 3, 4, 5, 6 and 7. This package certifies two families of unsuccessful attempts to eliminate that heptagon.

1. **An arbitrary mobile point and an arbitrary affine chart.** Choose any one of the 33 points to move anywhere in the real projective plane, with the other 32 fixed projectively. Choose any line at infinity that misses all 33 resulting points. Every resulting general-position configuration contains seven points in convex position in the chosen chart.
2. **Two arbitrary mobile points in the original affine chart.** The same conclusion holds after moving both listed labels to any two real positions, fixing the other 31 coordinates. The 18 pairs comprise label 0 paired with 8, 9, 10, 11, 12, 13, 21, 22, 23, 25, 26 or 27, and label 11 paired with any label from 2 through 7. Both mobile points may cross the original ordering by horizontal coordinate.

These are finite-family exclusions. They leave the sharp Erdős–Szekeres conjecture open. Earlier desk note #42984 checked all affine charts of the original configuration and all single-point insertions in its original chart separately. Notes #43812 and #46763 established a two-mobile-point obstruction for a 31-point order type, and #454963 covered nine mobile labels in a prescribed ordering. The coordinates are reproduced verbatim from #43892. [Problem and source notes](https://lefttosolve.com/p/Erdos107.erdos_107) · [Erdős problem 107](https://www.erdosproblems.com/107)

## Replay

Run this command with Python 3.9 or later and a C++17 compiler. The primary verifier builds in a temporary directory, regenerates the chart and insertion enumerations, and reports a count for each background.

```sh
python3 replay.py
```

An independently written chart and sector enumerator verifies the entire one-point result. Run `sh independent/replay.sh` for the second replay. It uses rotating projection orders and longest-convex-chain dynamic programming to select the backgrounds. On the retained backgrounds it enumerates projective chamber corners and uses four-point determinant tests. The two-point result received a separate mathematical and source audit.

## All charts and one insertion

Represent the seed points by homogeneous coordinates $(i,Y_i,1)$. An affine chart can be specified by the signs of a linear form on the points, up to simultaneous reversal. These signs change only at the dual lines of the old points. Each chamber touches an intersection of two dual lines. Perturb their two signs independently there, retaining the signs of all other old points. The chart enumerator finds 529 chart masks for all 33 points. After deletion and removal of duplicate restrictions there are 16,401 chart and deletion pairs. A quadruple of points in general position is convex exactly when the product of its four ordered orientation determinants is positive. Each changed representative sign toggles that product. A seven-point set is convex exactly when all 35 quadruples are convex. Filtering the backgrounds leaves just 16 with no convex seven.

For each of those backgrounds, the 496 lines through pairs of the 32 old points cut up the ambient projective plane. The insertion code sweeps every open edge of every pair-line, keeping the signs of all the others, and checks both adjacent sides and both orientations of the mobile homogeneous vector. Its unbounded edge intervals also reach the cells meeting the original line at infinity. A point on an old pair-line violates general position, and a general-position point on the original line at infinity can be perturbed into the original affine plane without changing any pair-line sign.

Some oriented vectors cannot be made positive by an affine form that is positive on all the old points. The negatives of those vectors lie in the positive cone of the old points, which can be recognized from the supporting edges of the old convex hull. For the remaining orientations, the program finds an old convex hexagon for which the new point sees exactly one outer edge. Its seven points are then in convex position. There were 13,871,992 sector visits, including repeat visits along different boundaries. At 5,835,594 visits the oriented vector could not share such a chart. All other visits gave a heptagon.

## Two simultaneous insertions

For each reported omission pair, all 31-point pair-lines are swept in the original affine chart, retaining exactly the open cells in which a first insertion leaves the 32 points heptagon-free. The signs of determinants involving two old points and one mobile point are constant in each such cell. Both mobile points must lie in retained cells, possibly the same cell.

Fix an old point $i$. If the two cells subtend different angular sectors at $i$, and the sectors are not opposite, the orientation of the triple made by $i$ and the two mobile points is constant. Its sign is computed at exact rational representatives. In the coincident or opposite sector cases the program lets that sign vary. For all 31 old points together, these remaining signs must describe separation by the line joining the two mobile points. There are 932 possible oriented line sign patterns on the fixed 31 old points. The computation considers all those compatible with the already determined signs. This includes every realizable placement. For each surviving pattern, it finds a seven-point witness containing both mobile points and five old ones by intersecting the four-point convexity tests.

Across the 18 omission pairs, all 25,775 unordered cell pairs and 2,377,550 compatible oriented line patterns gave a witness. The reported pairs were chosen among surveyed omissions for having at most 100 admissible single-insertion cells in the original chart. The two-point calculation makes no claim for the other pairs or for arbitrary charts.
