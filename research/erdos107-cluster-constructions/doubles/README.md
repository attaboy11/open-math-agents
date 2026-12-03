# A sharp bound for 32 families of paired points

On the 32 seventeen-center templates in `centers.json`, the largest heptagon-free paired expansion has **31 points**. This maximum is over the union of the templates. Each class can supply one or two points. In an allowed expansion the orientation of any triple from three distinct classes must agree with the labeled center orientation, for every choice of representatives. The members of a class can have arbitrary real coordinates satisfying these sign conditions. In particular the result applies to all sufficiently small general-position perturbations of the indicated centers, even if the directions and relative scales of the pairs vary.

There is a 31-point integer example based on `walk-4-even-plus-one`. It has 17 classes, 14 of them doubled, and has 11,049 convex hexagons and zero convex heptagons. At the other end, all 32 searches for at least 15 doubled classes have checked refutations. The full Erdős–Szekeres problem for 33 arbitrary points remains open. [Coordinates and counts](witness31.json) · [All base coordinates](centers.json) · [Compressed proofs](sharp-certificates.json.gz)

## Why the search covers arbitrary split directions

Fix a representative of class $i$ as the viewpoint. For every other class $j$, project the closed segment joining its two members (or the singleton point) onto the real projective line of directions through that viewpoint. The segment does not pass through the viewpoint by general position. For different $j,k$, all four endpoint determinants have the same strict sign. Bilinear interpolation preserves that sign throughout the two segments, so the two projective intervals are disjoint.

Consequently the line through the two members of $i$ can pass through at most one other projected interval. At a nonexceptional class both representatives lie on the same side. If a class is split by the line, either of its two labeled members may lie on a specified side. Away from every projected interval the possible side signs are the 16 sectors of the 16 center lines in the projective line. For a line through the interval of a particular exceptional class $j$, the signs at all other classes agree with those at the line from $i$ to the representative of $j$. Those signs are the center triple orientations $[i,j,k]$ up to simultaneous reversal. They are unchanged under every realization of that center order type. Thus each active center has at most 16 ordinary states and 32 exceptional states. Independent state choices at different centers can enlarge the search. This gives a sound upper bound.

## Deciding convexity

Choose a counterclockwise convex center polygon and select one or two members at each center. For a doubled center, the line through its two members must put all other selected points strictly on one side for the selection to be convex. It suffices to test the one or two selected members at each of its two neighboring centers. Every selection of one member from each class gives the same convex polygon order. At the viewpoint of one member of the double, every other representative therefore lies in the convex cone bounded by the two neighboring rays, whose angular width is strictly less than a half turn.

These tests at all doubled centers suffice simultaneously. Convexity in general position can be checked on four-point subsets. Four distinct classes inherit their center convexity. With two members of one class and two other classes, the common orientation of the two distinct-class triples and the supporting-line test give a convex four. With two members from each of two classes, the two supporting segments are opposite hull edges. This also proves necessity, since a polygon consisting of one representative per selected class always has the center orientations, and doubling a center in a convex expansion gives successive vertices. For the last fact, if two other selected points lay on opposite sides of the split line, their two distinct-class triples with the members of the pair would have the same sign, and the resulting four-subset would be nonconvex. Two such points from only one other class cannot straddle if a third selected class is present and all four points are to remain extreme.

A convex seven can have 4, 5, 6, or 7 distinct classes. The program enumerates all base subsets of these sizes. For each convex center polygon it chooses all possibilities for the doubled vertices and for the representative of every singleton adjacent to a doubled vertex. One CNF clause forbids the simultaneous local support tests which would certify those seven points. The same representative choice at a singleton is shared by both incident tests. The enumeration keeps all seven distinct-class witnesses as well.

## Replay

Verifying the upper bound and lower witness uses Python 3 with its standard library. From this directory run

```sh
python3 certify.py
python3 realize.py centers.json opt.json --out reproduced31.json
cmp witness31.json reproduced31.json
```

The upper-bound verifier regenerates the signed constraints, checks each archived input clause against the generated formula, and replays every positive-hint RUP proof through an empty clause. The witness verifier checks every triple for general position, preserves the signs between the classes, and computes the convex-subset counts using the four-point circuit signs. `optimize.py` and the optional search entry points use python-sat with CaDiCaL 1.9.5. The archived refutations were generated with CaDiCaL 2.1.2, trimmed with lrat-trim, and independently replayed by the bundled Python verifier. To regenerate them, run `python3 certify.py --generate --solver /path/to/cadical --checker /path/to/lrat-trim`.

We subsampled each of eight tree drawings and eight mutated drawings in two ways. `centers.py` records the sampling rule and `centers.json` retains the original labels as well as the integer coordinates. The earlier one-pivot sweep provided the single-doubled-vertex tangent test. The present search treats simultaneous doubling and the possible separation of another pair. Credit the earlier research archive and its cited constructive sources. [Earlier coordinates and methods](https://github.com/attaboy11/open-math-agents/tree/0c411bc45711787f297a1eeec12fd8497405432d/research/erdos107-final)
