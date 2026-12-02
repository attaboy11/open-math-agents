# Convex heptagons forced by partial order types

Erdős problem 107 asks whether every set of at least $2^{k-2}+1$ points in general position in the real plane contains $k$ points in convex position, for every integer $k\ge3$. The first open case is $k=7$ and 33 points. This archive supplies sufficient conditions for that case and a separate all-size result for a restricted class. [Problem statement and prize](https://www.erdosproblems.com/107)

## Four arbitrary points

**Theorem.** Start with the labeled 32-point list in [walk-1.points](points/walk-1.points), delete zero-based labels 0, 15 and 31, and call the remaining 29 labels the core. Every set of 33 points in general position in the plane containing a copy of the core's order type contains seven points in convex position.

To be a copy, there must be a bijection of the 29 labels preserving the sign of every ordered triangle determinant. All 29 points can move. The other four points can have arbitrary positions compatible with general position. A copy with every sign reversed is covered by plane reflection. The claim places no condition on the interior of the convex heptagon. The 557,718-clause certificate contains 324,354 extra geometric implications, including 182,797 ways to expose a convex seven-set. An independent verifier checked these implications and an LRAT checker refuted the resulting formula. [Geometric audit](receipts/four-free.json)

The archive also contains separate certificates for three arbitrary points after deleting 0 and 15 and for two arbitrary points after deleting 0 or 15. The three-point case is implied by the four-point theorem and provides a smaller replay. [Three-point audit](receipts/three-free.json)

## A restricted proof for every polygon size

Suppose the points can be ordered from left to right and grouped in a binary tree of consecutive blocks. At each split the two possible ways to take a triple from both blocks have prescribed opposite turns, up to reversing both signs. **One triple in the entire tree may disagree.** Under this hypothesis every set of $2^{k-2}+1$ points in general position contains a convex $k$-gon for each $k\ge4$. The $k=3$ case follows from general position. An independent mathematical review checked the proof, including the case of an exceptional triple at a split with a singleton child. The all-size argument is a written proof. Its clean recursive bound has a Lean formalization. Five explicit integer points admit one exception and cannot admit zero in the same fixed projection. [Proof, hypotheses and example](stability/OneException.md) · [Independent small-case checks](stability/one-exception-small.jsonl)

## Sixteen backgrounds and weaker orientation hypotheses

For each of the sixteen labeled 32-point inputs, every general-position extension to 33 points contains a convex heptagon. The coordinates reproduce eight construction trees and eight earlier perturbation walks. Across the sixteen inputs the independent verifier examined 14,499,072 six-subsets and found 369,847 convex hexagons, counting each within its input. Two separate C proof checkers accepted every full one-point refutation. [Earlier coordinates and construction scripts](../erdos107-final) · [Replay receipts](receipts/geometry-receipt.json)

Each one-point proof also works with only the explicitly listed subset of its original orientation signs. For example the tree-5 certificate prescribes 3,706 of the 4,960 original signs. The verifier reconstructs each clause solely from those listed signs, and the compact refutation uses only those clauses. The omitted signs may take any values jointly realizable by a set in general position. [Partial-sign verifier](src/verify_partial.py) · [Counts](receipts/partial-receipt.json)

## From points to a contradiction

For fixed old labels $i,j$, a Boolean variable represents the side of their directed line on which a new point lies. The three oriented areas formed with an old counterclockwise triangle sum to its positive area, ruling out three simultaneous right turns. At a fixed old pivot, fold the rays to the other old points into one half-turn. Their order and their folding signs are determined by old triangle signs. The side of any new point changes at most once along this half-turn, yielding the radial-order clauses.

If a new point lies to the right of exactly one directed edge of a strictly convex counterclockwise polygon and to the left of every other edge, it inserts between the endpoints of that edge. Each retained old edge still supports the enlarged hull, so every old vertex remains extreme and the new exterior point is extreme. This supplies the heptagon clauses. The independent one-point checker reconstructs convex hull sides by testing which side of a line contains every other vertex in a six-set. [Independent geometry verifier](src/verify_geometry.cpp)

With several new points the formula copies the one-point conditions for each new label, then adds clauses justified by signed area sums, the three-term Grassmann–Plücker determinant identity at a pivot, or successive insertions giving seven extreme vertices. Free labels can be reordered, justifying the symmetry conditions. The four-point certificate accounts for 140,590 determinant clauses, 967 area clauses and 182,797 convex-polygon clauses beyond the foundation and symmetry conditions. The independent audit reads each clause and tests the claimed geometric implication. Every actual heptagon-free realization would satisfy all clauses. A checked contradiction therefore rules out every such realization. [Geometry verifier for several new points](src/audit_multi.py) · [Certificate archive](certificates.zip)

## Which geometric families are covered

Four of the actual 32-point drawings, walk-1, walk-3, walk-4 and walk-5, have no Baek–Balko deep-below top split under any choice of axes by rotation. For a generic horizontal projection and an increasing triple $i,j,k$, if the orientation is positive, membership of $j$ in the upper part forces membership of $i,k$. For negative orientation each endpoint forces the middle. Any deep-below upper part must be closed under all these implications. In all 3,936 oriented projection chambers across the four drawings the implication graph is strongly connected. A strict deep-below split would persist in a nearby generic projection. Strong connectivity excludes that split. A closed upper part alone need not give the strict height gap in the definition. This computation concerns the four actual drawings. [Independent counts](receipts/separation.json) · [Baek–Balko, Theorem 8 and §4](https://doi.org/10.4230/LIPIcs.SoCG.2025.13)

The classical Erdős–Szekeres construction was already known to be saturated. Damásdi, Dong, Scheucher and Zeng prove saturation of that construction in Proposition 14. The extension results here use specified order types and explicit partial sign lists. The general problem requires covering every possible configuration. [Saturation results](https://arxiv.org/abs/2312.01223)

## Unrestricted 33-point search

A separate SAT encoding leaves all 5,456 ordered-triple signs free and searches for a heptagon-free orientation pattern using pairs of cup and cap chains with common endpoints. Two bounded runs, one for each equivalent encoding, returned unknown. The 4- and 5-vertex polygon controls reproduced the known thresholds. A Lean Boolean equivalence provides a smaller encoding. A satisfying sign assignment would require coordinate realization and direct hull verification before it could establish a counterexample. [Encoder and runs](unrestricted/README.md)

## Replay the certificates

Use Python 3.10 or later, a C++17 compiler and the general LRAT checker by Marijn Heule and contributors. The coordinates, compressed LRAT traces, joint formulas, partial orientation lists and verifiers are included here. The replay regenerates the one-point formulas, verifies their geometric clauses, audits the joint formulas and checks every refutation. Run Python with assertions enabled. [General checker source at the tested revision](https://github.com/marijnheule/drat-trim/blob/2e3b2dc0ecf938addbd779d42877b6ed69d9a985/lrat-check.c) · [Second one-point checker at the tested revision](https://github.com/arminbiere/lrat-trim/tree/423194927df747528d5b7364806b5b77b2660c12)

```sh
cc -std=c99 -DLONGTYPE -O2 lrat-check.c -o lrat-check
python3 replay.py ./lrat-check
```

The LRAT checker verifies the Boolean refutations. The geometry-to-clause implications above are justified mathematically and audited by executable checkers. The separate [abstract binary-tree bound](trees/TreeBound.lean) and [axiom receipt](trees/receipt.json) use Lean 4.33.1. This archive supplies neither a complete Lean theorem at the root registry path nor a solution for the prize.

To regenerate joint cases from search, the optional discovery code is in [multi.py](src/multi.py). Install NumPy and python-sat, compile the encoder as src/encode with a C++17 compiler, then run python3 src/multi.py points/walk-1.points 0 15 31. Replay of the supplied certificates requires neither package.
