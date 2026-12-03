# A nine-comparison obstruction to planar realization

For nine labeled points in the real affine plane, the nine strict inequalities in `GapProducts.Ringel.ProductGuard` cannot all hold. Each inequality says that two signed products of triangle determinants in a three-term Plücker identity have the same sign. The theorem applies directly to arbitrary real coordinates and needs no ordering, distinctness, or general-position assumptions. In particular, the standard Ringel sign assignment forces these nine guards and has no real realization. [General determinant lemmas](Plucker.lean) · [Nine-point theorems and exact inequalities](Ringel.lean)

Each pivot gives a zero sum of three signed products, so when the product of two summands is positive, the absolute value of the third exceeds each of theirs. Taking logarithms turns products into sums of logarithms of absolute triangle areas. In the nine selected comparisons every term on the smaller sides occurs equally often on the larger sides. Adding the nine strict inequalities is impossible. The guards follow from 35 of the 84 published triple signs. The final sum has 18 distinct triangle magnitudes. [Selected comparisons](../best.json)

The Ringel arrangement dates to 1956. The sign table comes from the two projections published by Jeremy J. Carroll. The present Lean proof checks the selected pivot identities by polynomial normalization and derives the contradiction by linear arithmetic. [Table, conventions and source credits](../sources/README.md)

With Lean 4.33.1 and the Mathlib revision in the receipt, run the following from this directory with your Mathlib project's Lake environment active. Prepend this directory to the project's Lean search path so that the two freshly built local modules can be imported.

```sh
export LEAN_PATH="$PWD:$(lake env printenv LEAN_PATH)"
lean -o Plucker.olean Plucker.lean
lean -o Ringel.olean Ringel.lean
lean Audit.lean
```

The mathematical sources are self-contained apart from Mathlib. Regeneration additionally requires `../best.json`, `../ringel-input.json`, and `../sources/ringel.json` in the indicated places. Running `python3 build.py` recreates `Ringel.lean` and checks the integer term counts and orientation convention. The source audit also compiled the two mathematical files concatenated in a clean temporary directory. [Axiom log](audit.log) · [Pinned replay receipt](receipt.json)
