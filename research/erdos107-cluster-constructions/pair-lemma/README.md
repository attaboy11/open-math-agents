# Convex polygons in paired point clusters

The seventeen labeled centers in `strongest-blockers.json` have **163 convex hexagons and no convex heptagon**. Replace each center by one or two points in general position, so that each triangle selected from three distinct clusters has the orientation prescribed by the centers. Any such configuration with **31 or more points contains a convex heptagon**. In fact, four particular centers must be singletons if the configuration is heptagon-free. This gives an upper bound of 30 for this family. [Coordinates and nine supporting hexagons](strongest-blockers.json) · [Verification receipt](verified.json)

The centers are labels 0, 1, 2, 7, 8, 9, 10, 11, 12, 14, 15, 22, 25, 26, 28, 29 and 31 of the archived 32-point `walk-1` drawing, in that order. The four required singletons have source labels **0, 9, 10 and 14**. The result allows arbitrary displacements that preserve the stated triple signs. It also holds if each new point is placed anywhere in its center’s closed square of coordinate radius **1/380160**. This family does not exhaust the general 33-point problem. [Archived source coordinates](https://github.com/attaboy11/open-math-agents/blob/f3e9fb0d251d04b97ffe01d356d937e9a3ab981a/research/erdos107-order-type-extensions/points/walk-1.points)

## Exact rule for generic splits

Take finitely many centers in general position and replace each paired center pᵢ by pᵢ±εvᵢ. Assume vᵢ is nonzero and parallel to no segment joining its center to another. For all sufficiently small positive ε, the signs of triples from three different centers agree with their original signs, and the signs against the oriented line through the i-pair are constant on every other cluster. These two sign properties suffice for the rule below, even when the copies are far apart.

For a convex subset C of the centers and a paired center i in C, call i eligible when all other centers of C lie strictly on the same side of i’s split line. The largest convex subset in the expansion has size

    max over convex center subsets C of (|C| + number of eligible paired centers in C).

Both copies of every eligible center can be used simultaneously, along with one arbitrary copy of every other center in C. If C is a polygon of at least three vertices, testing eligibility only needs the preceding and following vertices. All the remaining rays at that vertex lie in the angle spanned by its neighbors. For one or two centers the condition is vacuous or involves a single ray.

To prove the formula, recall that a general-position planar set is in convex position if and only if all its four-point subsets are convex, by the planar Carathéodory theorem. For four labeled points a,b,c,d the signs of their affine dependence coefficients are [bcd], −[acd], [abd], −[abc], where [abc] is signed twice-area. The four points are convex exactly when the coefficients split two positive and two negative. There are three cases for a quadruple from the expansion.

- Four distinct centers keep the original convexity test.
- For a pair i−,i+ and representatives j,k of two other centers, the signs of [i−jk] and [i+jk] are equal. They already contribute one positive and one negative coefficient. Convexity is therefore equivalent to [i−i+j] and [i−i+k] having the same sign.
- Two pairs always form a convex quadruple under the stated constant-side hypothesis. Either pair’s endpoints agree against the other pair’s line, giving two positive and two negative coefficients.

`PairRule.lean` checks the combinatorial equivalence for all center selections, for any linearly ordered label type and arbitrary sign functions. Its input predicate is the four-point convexity test on copied signs. The passage from that predicate to geometric convex position is the preceding planar argument. [Lean theorem](PairRule.lean) · [Kernel axiom report](pair-rule.log)

## The four mandatory singleton centers

Consider any one of the four named centers i and select one representative from every cluster. At i select the first member of a putative pair. The representatives form a realization of the 17-center order type. Fold the 16 rays at i into the half-turn starting from one designated ray, reversing vectors where necessary. The folding signs and the order of the folded rays depend only on the signs of triples at i. Testing the open chambers and their boundary rays therefore covers every projective line direction in every realization. Reversing the orientation of the line reverses all of its side signs together.

For every such state at i, at least one recorded convex hexagon has its other five vertices strictly on a common side of that line. The four centers use respectively 2, 3, 2 and 2 hexagons. Apply the test to the line between i’s actual two members. Every triple through i and two other centers retains its sign for both members, so the quadruple test proves that the two members together with the other five hexagon representatives are strictly convex. This proves each singleton requirement separately. At most thirteen of the seventeen centers can then be doubled. This argument does not require either axis direction to be generic or small and does not assume that every other cluster is on a single side of that axis.

## Quantitative neighborhood

The largest coordinate difference between centers is R=23759. Moving each point from its nominal center by coordinate distance at most δ=1/380160 changes each determinant from three distinct centers by at most 8Rδ+8δ², which is smaller than one. All original determinants are nonzero integers, so all transversal triple signs remain unchanged. The preceding order-type argument applies. The verifier additionally computes exact positive angular margins on the actual coordinates. It writes a direction of unit maximum norm as (1,t) or (t,1), up to sign, with −1≤t≤1. Each signed area against a center ray is then affine in t. The best common-side margin on the listed hexagons is piecewise affine, so its minimum occurs at an endpoint or at a crossing of two such affine forms. The four exact minima are 73/367, 3/199, 914/1195 and 217/2544.

## Independent checks

```sh
python3 verify_blockers.py strongest-blockers.json
lean PairRule.lean
python3 make_covers.py
lean AngularCovers.lean
```

The Python checker uses only the standard library. It enumerates all six- and seven-point center subsets using the affine four-point criterion, verifies every supporting hexagon by signed area, and checks all 32 sign-based radial states at each of the four centers. It also computes the margins with exact rational arithmetic. Use pinned Lean 4.33.1 with Mathlib on the search path for the theorem. The finite searches that selected these centers used the previously archived heptagon-free drawings. The certificates and independent verifier suffice to reproduce the stated bound.

The four theorems in `AngularCovers.lean` separately check the required strict common-side disjunction for every nonzero real direction at the four specified coordinate centers. Each linear form is the determinant of the direction and one adjacent center ray. The generator reads the cyclic hexagons from the certificate. The transfer to every realization of the same order type uses the folded radial-state argument above. [Four Lean theorems](AngularCovers.lean) · [Kernel axiom report](angular.log)

A separate soundness review covers the more general SAT model in which a pair line can separate another pair. [Review of singular directions](singular-review.md)
