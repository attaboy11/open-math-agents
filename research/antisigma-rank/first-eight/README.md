# The exact first eight terms of OEIS A231364

The first eight terms are **1, 2, 5, 6, 8,585, 8,586, 16,119, 16,120**. The eighth entry in the sequence data was printed as 16,020. This Lean theorem proves the corrected value for the original predicate, which asks whether an integer has a distinct positive mate with the same sum of nondivisors. It also establishes all seven earlier positions. [OEIS A231364](https://oeis.org/A231364/internal).

The four equal-value pairs up to this boundary are (1,2), (5,6), (8585,8586) and (16119,16120). The proof of the four-neighbor bound covers every possible positive mate. A certified hyperbola calculation packs the divisor sums for the entire initial window and verifies that no other pair at gaps 1 through 4 can occur. The final argument converts the exhaustive membership classification to `Nat.nth P 0` through `Nat.nth P 7`, with zero-based indices in Lean.

The theorem `AntisigmaPacked.first_eight` has no hypotheses and uses propext, Classical.choice and Quot.sound. `Independent.lean` restates the eight ranks against the registered predicate and imports the proof. An independent replay recompiled the finite certificate, the bridge to the unrestricted predicate and the complete first-eight theorem against their pinned prerequisites. The Python reproduction independently sums complementary divisor pairs.

Run `bash replay.sh` with project Lean 4.33.1 on PATH and its pinned compiled Mathlib libraries on LEAN_PATH. The script compiles all project sources needed for this theorem from scratch. This prefix was checked independently of the search for the ninth and tenth terms in the registry. [Original research and attribution](../README.md).
