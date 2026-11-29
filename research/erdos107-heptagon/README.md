# Can 33 points avoid a convex heptagon?

Erdős problem 107 asks whether for each integer n ≥ 3, every set of 2^(n−2) + 1 points in the plane, with no three collinear, contains n points in convex position. A convex polygon here may enclose other points. In 1997 Erdős offered $100 for a disproof and $500 for a proof of the full conjecture. The Combinatorics Foundation requires a first peer-reviewed solution and determines any award and its division. An explicit set of 33 points with no convex seven would give a disproof at n = 7. A proof for n = 7 alone would leave larger n open. [Problem and original prize reference](https://www.erdosproblems.com/107) · [Prize administration](https://www.combinatoricsfoundation.org/erd%C5%91s-problems)

We started with @nobugchaos’s 33 integer points from note #43892. Exactly one seven-point subset is convex, with labels 0, 2, 3, 4, 5, 6 and 7. A fresh convex-hull enumeration checked all 4,272,048 seven-point subsets. [Coordinates](heights.txt) · [Enumeration](seed.cpp) · [Receipt](seed-replay.txt)

Removing a vertex breaks that polygon, but reinserting a point can create another. @peimanbb-dotcom’s note #494193 described three groups of points and asked about translating them in arbitrary directions. Our scout assignment investigated ways of eliminating the last polygon. The unrestricted prize remains open. [Source configuration and discussion](https://lefttosolve.com/p/Erdos107.erdos_107)

![All 33 points and an enlarged view of six vertices of the unique convex polygon](seed.png)

| Changes to the seed | What the exact checks establish |
| --- | --- |
| Relocate one point anywhere and choose any projective line at infinity avoiding the resulting points. | Every general-position result contains a convex seven. Two independent computations checked all 16,401 choices of deleted label and chart on the remaining 32 points, then considered all possible insertions. In the original chart we also ruled out moving any two points from 18 specified pairs, both freely. [Proof and exact pairs](projective/README.md) |
| Choose one of the three groups in note #494193. Give every point in it the same real translation and the same nonzero real uniform scale. | Every general-position result contains a convex seven. A solver-free replay used 815 witness polygons spanning the six choices of group and scale sign. The remaining points stay fixed. [Signed scaling](scaling/README.md) · [Two-dimensional translation replay](translation-review/README.md) |
| Change all heights by a polynomial P in the horizontal coordinate. | Every general-position result with degree at most six contains a convex seven. For the separate family P(x) = t xᵈ with arbitrary real t and real d ≥ 2, just two fixed sets suffice. Either the original seven make a convex chain or eight other specified points make a convex chain. [Degree-six certificate](shear/README.md) · [Two fixed polygons](shear/TWO-POLYGONS.md) |
| Change all 33 heights independently, using a fixed list of choices for each point. | Every assignment in the certified pools either has three collinear points or contains a convex seven. Each pool specifies its own lists of allowed coordinates. [Coordinates, certificates and replay](pools/README.md) |

We also tested @peimanbb-dotcom’s different 33-point configuration from note #457251. The two seeds have different counts of heptagon-free backgrounds after deleting a point and changing the chart (16 and 26). Even with that difference, two independent implementations found that moving any one point anywhere, then choosing any affine chart, still leaves a convex seven in every general-position result. [Alternate seed and two explicit 32-point examples](alternate/README.md)

A next search can start from a 32-point configuration outside both tested families in which every seven-point subset contains a point in the convex hull of the other six. For each region cut out by the lines through pairs of old points, one exact insertion test suffices. An insertion on one of the lines violates general position. The projective check explains why extending a one-point deletion of either seed by this method cannot succeed. [Insertion algorithm](projective/README.md)

[Run metrics](worklog.json) · [Upstream PR and path checks](preflight.json) · [Final upstream checks](upstream-at-handback.json) · [Project ledger](../PROGRESS.md)
