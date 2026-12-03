# A 28-point order type forces a convex heptagon after five arbitrary additions

Start with the 33 labeled points in `compact.points` and remove labels **0, 10, 13, 20, 32**, counting from zero. Every general-position set of 33 points containing a labeled realization of the remaining 28-point order type contains a convex heptagon. The 28 retained points may vary as long as they preserve the orientation of every triple. The other five points may lie anywhere in the plane. Reflection covers the globally reversed orientation convention. [Original drawing](https://github.com/attaboy11/open-math-agents/blob/4736169fa5e71db03e2d6a39991cbd2eadccf04a/research/erdos107-variable-gaps/search/compact.points) · [28+5 certificate](cases/compact-d0-10-13-20-32.tar.xz)

The certificate uses 23,128 clauses. An independent geometric verifier classified 19,842 as one-point conditions, 144 as fresh-label ordering conditions, 1,953 as determinant relations, 22 as affine-area relations, and 1,167 as convex-heptagon witnesses. Both independent LRAT checkers verified the contradiction. The archive is 718,488 bytes, with SHA-256 `2a97db9d25947a1ca74a4a9d70da68e4db5761cc282273330057dd32680bb383`. [Verification receipts](verified.jsonl)

## Moving vertices of the unique heptagon

The original drawing has exactly one convex heptagon, on labels 10, 11, 12, 13, 14, 15 and 32. The original drawing is in general position. Deleting any vertex of that heptagon therefore gives a heptagon-free configuration.

Seven further proofs each permit the arbitrary replacement of three vertices. Their triples use the seven lines of the Fano plane on these labels. Each of the 21 pairs lies in exactly one triple below. Consequently, moving **any two vertices of the original heptagon** anywhere still leaves a convex heptagon, provided general position holds. In each triple case the 30 retained points may likewise vary within their given order type.

| Arbitrary labels | Retained labels | Certified clauses |
|---|---:|---:|
| 10, 11, 13 | 30 | 15,682 |
| 11, 12, 14 | 30 | 16,864 |
| 12, 13, 15 | 30 | 12,473 |
| 13, 14, 32 | 30 | 15,000 |
| 10, 14, 15 | 30 | 16,720 |
| 11, 15, 32 | 30 | 13,532 |
| 10, 12, 32 | 30 | 11,611 |

A further proof permits arbitrary replacement of labels 10, 13, 20 and 32. The three initial two-point trials used pairs (10,32), (12,14) and (13,20). Each of the 12 independently checked archives names all free labels in its metadata. Their total compressed size is 3,236,732 bytes. [Archive sizes and hashes](packing.jsonl)

## Reproduce

Run `python3 check_geometry.py compact.points` to recalculate all convex-subset counts, and `python3 check_coverage.py` to verify the block design and the published certificate hashes. To rerun the geometric and LRAT verifiers for every case, use the instructions in the [replay guide](README.md).

The 28-point hypothesis restricts which 33-point order types are covered. The unrestricted 33-point case of Erdős #107 remains open. [Problem statement](https://www.erdosproblems.com/107)

## Comparison with the earlier complete order types

For every 29-point subset of the new drawing, the comparison checked the previous 29-point `walk-1` core. It also checked the previous 30-point and both 31-point cores, plus all sixteen earlier 32-point drawings. No complete type matched, even after arbitrary relabeling and reflection. For each unordered point pair the verifier counts the points on its smaller side, an invariant under relabeling and reflection. The histograms of these counts already separated every candidate that survived the hull-size test. The older certificates using partial lists of orientations have different hypotheses. [Comparison implementation](preflight/compare.cpp) · [Counts](preflight/compare.log) · [Earlier archive](https://github.com/attaboy11/open-math-agents/tree/f3e9fb0d251d04b97ffe01d356d937e9a3ab981a/research/erdos107-order-type-extensions)
