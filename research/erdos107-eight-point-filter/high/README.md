# Extending an ordered point set above or below all its pair-lines

For a finite family of real planar points and any prescribed abscissa X, there are numbers H and L such that (X,Y) is strictly above every line through a left-to-right pair when Y>H, and strictly below every such line when Y<L. In particular, for any finite sequence with strictly increasing x-coordinates, one can append a new rightmost point so that all newly formed triples turn counterclockwise, or so that all turn clockwise. [Lean geometry and concrete Ringel corollary](High.lean)

For an ordered pair a,b, the line height at X is a.y+(b.y−a.y)(X−a.x)/(b.x−a.x). The denominator is positive. Comparison with this height is exactly comparison of the signed area with zero. Finite bounds on these heights work for all pairs simultaneously, including when the family is empty. The sign convention is twice the signed area (b.x−a.x)(c.y−a.y)−(b.y−a.y)(c.x−a.x).

The theorem `GapProducts.High.forbidden_restriction` applies to any Boolean sign table on n+1 sorted labels whose triples containing the last label all have one prescribed sign. If the larger table has no realization in its prescribed x-order, neither does its n-label restriction in its prescribed x-order. Its proof appends a point by the construction above and verifies every triple, as well as strict increase of the enlarged x-coordinate sequence. [Generic transfer statement and proof](Transfer.lean)

For the particular Ringel table archived in the preceding work, all triples (0,j,k), for 0<j<k, are positive. The theorem `GapProducts.High.not_ringel_tail_in_order` therefore excludes a realization of its restriction to labels 1,…,8 **in that increasing x-order**. It gives a putative realization a high rightmost point, labels that point 0, and uses the cyclic invariance of signed area. The earlier nine-point theorem has no x-order hypothesis; it applies after this relabeling. Separate orbit enumeration determines how many other ordered eight-point signatures inherit exclusions. [Ringel sign source](https://oriented.sourceforge.net/examples/ringel-0.html)

## Replay

Use the Mathlib version named in the receipt, and pass the directory containing the earlier checked `Plucker.lean` and `Ringel.lean`. The command flattens the four mathematical sources into a temporary file and checks their declarations from source, then audits the seven named lemmas. The `LEAN_PATH` supplied by Lake must include the pinned Mathlib libraries.

```sh
lake env python3 replay.py --ringel-dir previous --out local-receipt.json
```

[Reproduction script](replay.py) · [Axiom audit](audit.log) · [Kernel receipt](receipt.json)
