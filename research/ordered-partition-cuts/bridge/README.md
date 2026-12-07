# The two weighted cut-incidence systems in MO 515645

Lean proves that the exact registered H1 holds if and only if two rational flow systems on fixed-size subsets have solutions, at total size and coarse rank (21,15) and (32,23). A supported ordered tuple is determined by its occupied interior
boundaries. A fine tuple is adjacent to a coarse tuple exactly when deleting
one of its occupied boundaries produces the coarse tuple.

The registration uses all bounded tuples. Its multinomial mass vanishes
outside the positive compositions of the prescribed total. The equivalence
in `TwoRankCuts.lean` preserves the original current, caps, and balance
conditions on that domain. In `WeightedMasks.lean`,
`weighted_sum_masks` reindexes any mass-weighted observable by the
fixed-cardinality subsets of the interior positions. `neighbor_mass_sum`
specializes the equality to the denominator used to normalize each fine
row. It selects precisely the lower-neighbor masks, with their native
multinomial masses. Position i encodes a cut following the first i+1 units.

`MaskMass.lean` evaluates the native mass at any subset from its concrete
positive run-length list as n! divided by the product of the run factorials.
`SupportRestriction.lean` restricts a global potential to supported tuples.
`FullMaskEquivalence.lean` then uses `SupportExtension.lean` and
`MaskSystem.lean` to prove both directions for the full registered H1. Every
candidate supported potential extends back to an admissible native potential
when its mask-system equations hold.

These results leave existence of the two required flows and validation of
the external numerical certificates as separate questions. The external C++ combinadic rank and the Lean subset still need an equivalence before applying the large certificate.

## Provenance

The original question is Giovanni Rossi’s. The registry credits
@Aryan-Poonacha for its native statement. [MathOverflow](https://mathoverflow.net/questions/515645)

The evaluation of the three index ranges in `ListRows.lean` and the
monotone-surjection test in `RegisteredRows.lean` adapt bdharris26’s public
adjacent-merger argument. This package independently compiles the adapted
lemmas against the merged parent. Its imports contain only the pinned
registry files and the modules listed below. [Frozen proposal source](https://github.com/bdharris26/open-math-agents/blob/58febc1d538dd03229e867a865daeb75b12cf6ab/reductions/mo-515645.R1.H2.R1.H1.R2.lean#L781-L833)

The two exceptional ranks were identified in nickpon’s reduction and
independently checked in our Dec 3 archive. `RankFilter.lean` reuses
the archived, kernel-checked Stirling table. `RegisteredCuts.lean` adapts
the support test from the same archive.
[Rank reduction](https://github.com/lefttosolve2/open-math-agents/pull/159306) ·
[Dec 3 archive](https://github.com/attaboy11/open-math-agents/tree/research/progress/research/three-targets-dec03/ordered-partitions)

The current proof composes the list and tuple bridge with
`CutIncidence.lean`, `CutLevels.lean`, and `BooleanLevelEquiv.lean`.
The former establishes deletion of one cut. The other two construct the
bijection from positive lists onto a fixed level of the Boolean lattice.

## Replay

Use the registry’s pinned Lean 4.33.1 and compiled Mathlib. Export its Lean
library search path in `LEAN_PATH`, and set `LEAN_BIN` if necessary.
From an environment already provisioned for the pinned project, the
following command builds all imports from source in a new temporary
directory and prints the axiom audit.

```sh
bash replay.sh
```

The script defaults to the adjacent `../ord` directory for the three generic
cut modules. Set `CUT_DIR` to their absolute directory for a different
package layout. The two shared flow modules default to `../kernel`, overridable
with the absolute directory `KERNEL_DIR`. It downloads the three exact upstream source blobs, hashing
each before compilation. For an offline replay use `PARENT_DIR` pointing
to their absolute source directory with `OMAStatements` and `OMAReductions`
subdirectories. The upstream open root statement carries its registry
placeholder. The declarations listed in `audit.log` use the standard
`propext`, `Classical.choice`, and `Quot.sound` axioms.

The optional `Mass21.lean` corollary identifies the exact native mass
with 844,757,641,728,000 times its normalized integer whenever the
record passes the factorial-product weight test. `WITH_MASS21=1 bash replay.sh`
also compiles the numerical decoder and this corollary, using the sibling
`root` and `review` source directories (overrides `NUMBER_DIR` and
`REVIEW_DIR`).
