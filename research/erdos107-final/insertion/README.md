# Adding one point to a fixed 32-point seed

All eight tree seeds and their eight mutated configurations have no convex seven at 32 points. Every general-position insertion gives a convex seven. The two sweeps covered 3,468,112 and 3,475,808 edge-side probes, respectively.

For each input list, the points are $(i,Y_i)$ for labels $0$ through $31$. The candidate 33rd point ranges over the entire real affine plane in the fixed chart. It may appear anywhere in the horizontal ordering. Points on an old pair-line violate the general-position hypothesis.

From the parent directory, run the following with Python 3, a C++17 compiler and the GMP C++ development library installed.

```sh
python3 insertion/replay.py --seeds seeds.json --output insertion/local-seeds.json
diff insertion/seeds-receipt.json insertion/local-seeds.json
python3 insertion/replay.py --seeds mutations.json --output insertion/local-mutations.json
diff insertion/mutations-receipt.json insertion/local-mutations.json
```

The source enumerates old convex subsets by the four-point test. Four points in general position are convex if the product of the four ordered triple determinants is positive. A set is convex if every four of its points are convex, by the planar Carathéodory theorem. The traversal either returns an existing seven or lists every convex six. For each of those sixes the checker verifies the supporting boundary edges.

The 496 lines through pairs of old points partition the plane into open cells. Each line has a strictly positive coefficient of $y$ in the chosen orientation, so one can sweep along it by increasing $x$. The checker orders the intersections by exact rational comparison, groups simultaneous crossings, and tests both open sides of every interval, including the unbounded ones. Every open cell is incident to such an interval. Its side signs against all pair-lines determine which edges of every old convex hexagon are visible.

An insertion makes a convex seven with a particular old hexagon if it is strictly outside exactly one of its six edge half-planes. For each covered probe the code finds such a hexagon. Probe counts include repeated visits to the same open cell. If a cell survives, the code constructs exact homogeneous coordinates for a point strictly inside it and checks all 496 side signs. Python then independently checks every seven-subset of the 33-point candidate by direct four-point convex hulls.

All geometric arithmetic in the sweep uses GMP integers. Each receipt also reports input-specific coefficient limits and an upper bound on the size of the numerator products used in sorting. A 32-bit mask indexes the original points. Signed edge indices range from −496 to 496. The C++ build enables the undefined-behavior sanitizer.

This program specializes the attaboy11 team's earlier projective #107 insertion sweep to fixed affine coordinates and variable seed inputs. The input-generation provenance is described separately. [Erdős problem 107](https://www.erdosproblems.com/107)
