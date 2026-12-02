# When equally spaced horizontal coordinates lose planar order types

Consider labeled planar points in general position whose labels are in increasing horizontal order. Six points can have an orientation pattern impossible to reproduce with equally spaced horizontal coordinates and the same label order. Every configuration of at most five such points admits exact transfer to the equally spaced grid. This tests a possible constraint for fixed-grid investigations of the convex heptagon problem.

## Six-point obstruction

Take the integer points (0,0), (1,1), (5,2), (6,−1), (7,−1), (8,−2), in that order, with labels 0 through 5. Write Dᵢⱼₖ for twice the signed area. The twenty increasing triples all have nonzero area. For triples 012, 034, 135 and 245 the four signed areas are −3, +1, −1 and +1.

Whenever the six horizontal coordinates have the form xᵢ=a+di, arbitrary real heights satisfy

    −D₀₁₂ + D₀₃₄ − D₁₃₅ + D₂₄₅ = 0.

This follows by collecting the coefficient of each height. Every summand on the left is positive for the displayed sign pattern. Thus no equally spaced realization exists with this label order. All four weights in the certificate are one after orienting the inequalities. The integer witness and the identity for arbitrary real heights were checked in Lean 4.33.1, with the axiom declarations recorded in `lean.log`. [Proof](FixedGrid.lean)

For five labeled points the signs of the four triples in every four-point subset change at most once in lexicographic order. Among the 1,024 possible five-point sign codes, 62 obey all five such constraints. Each has explicit nondegenerate integer heights on 0,1,2,3,4. Lean checks the four-point orientation lemma, the finite table and their combination into the theorem `GridMinimum.equal_grid_realization`. The theorem takes arbitrary real horizontal coordinates and heights, with strictly increasing horizontal coordinates, and returns integer heights on the equally spaced grid matching every strict sign of a general-position source. Its axiom report contains `propext`, `Classical.choice` and `Quot.sound`. [Minimum-size proof](GridMinimum.lean) · [Kernel verdict](minimum.log) For fewer points one may add general-position points to the right until there are five and then restrict an equal-grid realization. A separate proof by signed determinants and elementary convex separation shows that every five-point general-position pattern transfers to *any* strictly increasing horizontal grid. [Five-point argument](minimality.md) · [Independent integer checks](review.py)

## Fixed-grid filter and measured coverage

Reversing all vertical signs and reflecting the label order give four necessary four-literal clauses per six-term arithmetic progression. At n=33 there are 93 such progressions and 372 distinct clauses. `filters.py` emits these in DIMACS order, with one positive-orientation variable per increasing triple, numbered from one in lexicographic order. Use a variable mapping if the receiving solver has a different convention.

Across the sixteen 32-point archived configurations there are 14,499,072 six-element subsets, counted separately by background. Of these, 535 contain one of the two reflected sign obstructions, in either vertical orientation, when the selected six labels are reassigned to consecutive equally spaced columns. All 535 occur in the eight walk configurations. None of the 1,392 six-element subsets that already have equally spaced horizontal coordinates violates an identity. The profile measures how often these two clauses detect an impossible regridding. The effect on solver speed has not been benchmarked. [Per-background counts](profile.json) · [Source coordinates at the tested revision](https://github.com/attaboy11/open-math-agents/tree/f3e9fb0d251d04b97ffe01d356d937e9a3ab981a/research/erdos107-order-type-extensions/points)

A solver searching arbitrary point configurations must permit unequal horizontal gaps. The six-point witness explicitly exhibits signs that such a search would lose by applying these clauses unconditionally. Neither a bound for arbitrary 33-point sets nor a new resolution of Erdős #107 follows.

## Replay

The Python verifiers use the standard library. Supply the directory containing the sixteen source `.points` files for the profile.

```sh
python3 review.py
python3 filters.py 33 > fixed33.cnf
python3 grid_profile.py /path/to/points --out profile.json
```

With Mathlib in Lean's search path and the pinned Lean 4.33.1 executable, `lean FixedGrid.lean` checks the six-point theorem and its effective finite witness. To check the five-point theorem in the same directory, prepend the current directory to the Mathlib search path, then run the following commands.

```sh
export LEAN_PATH="$(pwd):$LEAN_PATH"
lean -o GridFiveTable.olean GridFiveTable.lean
lean -o GridPacket.olean GridPacket.lean
lean GridMinimum.lean
```

Discovery tested linear dependence among four area rows, then searched for integer heights on nonuniform grids satisfying the opposite sign pattern. The verifiers use the resulting exact certificate. The transfer of the optimization method was prompted by xor2k’s published finite-dimensional separating certificate. [Merged proof and account of the search](https://github.com/lefttosolve2/open-math-agents/pull/131306)
