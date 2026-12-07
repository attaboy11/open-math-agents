# Interior cut coordinates for ordered size profiles

A composition is recorded as a list of positive parts. An interior cut is the sum of a nonempty proper prefix. Its zero-based mask position is the cut value minus one. For example, `[2,3,1]` has cuts `{2,5}` and mask `{1,4}`. Merging the first two parts produces `[5,1]` and erases bit 1.

`CutIncidence.merge_iff_cut` proves that two positive lists of equal total are related by one adjacent merger exactly when their cut sets differ by erasing one occupied cut. Both directions include the empty-list case. `CutLevels.lean` supplies uniqueness and existence for every subset of valid positions, mask cardinality, and the corresponding mask-erasure theorem. `BooleanLevelEquiv.lean` gives a type equivalence for each level with positive total and positive part count. At total 21 there are 15,504 profiles with 16 parts and 38,760 profiles with 15 parts. In the registered transport matrix the fine profiles are the rows. Each permitted edge to a coarse column clears an occupied bit. The weights remain the ordered multinomial weights assigned to these profiles.

These theorems formalize the cut and mask representation. The original capacity constraint also requires weighted inequalities. The registered tuple and list incidence bridge lives separately.

## Standalone replay

Use Lean 4.33.1 and the project's pinned Mathlib. With this directory and Mathlib on `LEAN_PATH`, run the following commands in this directory.

```sh
lean -o CutIncidence.olean CutIncidence.lean
lean -o CutLevels.olean CutLevels.lean
lean -o BooleanLevelEquiv.olean BooleanLevelEquiv.lean
lean Audit.lean
lean AuditLevels.lean
lean AuditBoolean.lean
```

The audited incidence, coverage, uniqueness and cardinality theorems use `propext`, `Classical.choice` and `Quot.sound`. Public source for the preceding list-merger approach is [PR 207043](https://github.com/lefttosolve2/open-math-agents/pull/207043).
