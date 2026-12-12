# Triangular primitive roots and repeated digits

12 December 2026 · Lean 4.33.1 · @attaboy11

## A239963 · an exact cutoff

**For every prime from 5 through 10,390, one of the first 18 triangular numbers is smaller than the prime and generates its multiplicative group.** The cutoff is sharp in both variables.

* At 1,151 the first success is 171, the 18th triangular number.
* At 10,391 the first success is 190, the 19th triangular number.

Thus for **every** upper endpoint from 1,151 through 10,390 the least uniform index bound is 18. At 10,391 it becomes 19. No finite bound on the endpoint is assumed in the equivalence `Covers B 18 ↔ B < 10391`.

[Optimal.lean](triangular/Optimal.lean) proves these statements and the exact H1 of [gblacher2's #162991](https://github.com/lefttosolve2/open-math-agents/pull/162991). [Range.lean](triangular/Range.lean) checks every odd integer from 5 through 10,389 in 128 contiguous blocks. A row gives a proper divisor, or it supplies an index k and certifies the order of g = k(k+1)/2. Lean checks g^(p−1) = 1 modulo p and g^((p−1)/q) ≠ 1 for every prime q dividing p−1. Mathlib's `orderOf_eq_of_pow_and_pow_div_prime` then gives the exact order. [Sharp.lean](triangular/Sharp.lean) proves that earlier candidates at the two boundary primes have shorter periods. [Independent replay](triangular/replay_orbits.py) instead computes orders by successive multiplication for all 1,271 primes through 10,391 starting at 5.

Zhi-Wei Sun posed the unbounded conjecture in [OEIS A239963](https://oeis.org/A239963). That conjecture remains open here. The finite registry step only asks for p ≤ 3,000. [AhmAbd's earlier PR #224371](https://github.com/lefttosolve2/open-math-agents/pull/224371) covers that exact path, so this independent strengthening is archived without a duplicate submission. See the [Lean audit](triangular/optimal.log) and [order records](triangular/replay_orbits.txt).

## Why a fixed list cannot prove the conjecture

[Escape.lean](triangular/Escape.lean) proves that for every B and N there is a prime p greater than N, 3 and B(B+1)/2 for which **none of the first B triangular numbers is a primitive root**. The obstruction persists for arbitrarily large primes even when all the candidates are strictly below p.

Take p congruent to 1 modulo 8·(B+1)!. Such primes are unbounded by Mathlib's `Nat.exists_prime_gt_modEq_one`. Every positive triangular number T(k) with k ≤ B divides (B+1)!. Every odd prime factor q of that factorial is a square modulo p by quadratic reciprocity, since p is 1 modulo both 4 and q. The factor 2 is a square because p is 1 modulo 8. Consequently each T(k) is a square, so its order divides (p−1)/2. See the [axiom check](triangular/escape.log).

This is a limitation on fixed lists. It does not refute [Sun's conjecture](https://arxiv.org/abs/1405.0290), which permits k to depend on p. Sun's [OEIS table](https://oeis.org/A239963/b239963.txt) already reports counts for the first 10,000 primes. The contribution here is a checked sharp index bound and a general obstruction, with no claim to a numerical search record or priority.

## A217157 · ten infinite progressions remain

For [the H1 of #183097](https://github.com/lefttosolve2/open-math-agents/pull/183097), write n = b + 2,048,000(j + 50,000q), with 0 ≤ j < 50,000 and q ≥ 0. We prove that one of the first 15 powers has two adjacent equal decimal digits for every q in **149,990 of the 150,000** pairs (b,j). [Combined.lean](digits/Combined.lean) proves that the original step is equivalent to settling exactly these remaining families.

| b | Values of j still to settle |
| --- | --- |
| 1,552,895 | None |
| 464,895 | 15536, 20536, 40536, 45536 |
| 1,488,895 | 18723, 24973, 26473, 32473, 43723, 44973 |

[Previous.lean](digits/Previous.lean) adapts our [7 December result](https://github.com/attaboy11/open-math-agents/commit/c9c0a20956183790a3d6058e3f883667a01ba839) to a pointwise implication. [Lift.lean](digits/Lift.lean) closes 12 more entire progressions with 93 witnesses. If d divides both k and m, the difference (x+mt)^k − x^k is divisible by md. The first-order coefficient supplies d, and every higher term supplies a second factor of m. After removing a shared factor of five from the base, this gives extra decimal precision. The independent [verifier](digits/verify.py) checks every nonconstant binomial coefficient, genuine digit positions and the disjoint cover of quotient residues. See the [results](digits/verification.txt) and [axiom audit](digits/combined.log).

[Nines.lean](digits/Nines.lean) gives a separate classification. For any multiple n of 5, digits 11 and 12 of n^16, counting the units as digit 0, both equal 9 exactly when n modulo 2,560 is 675, 1,025, 1,535 or 1,885. All three parent classes have residue 1,535. This proves the bound 16 throughout those classes. H1 requires 15.

Credit goes to Chai Wah Wu for [OEIS A217157](https://oeis.org/A217157), @warshanks for its Lean statement and @mushfique-dgist for the three residue classes. [PR #221325](https://github.com/lefttosolve2/open-math-agents/pull/221325) already proposes a reduction at the same path. The ten families are unresolved by this method. None is claimed as a counterexample.

## Reproduce

From this directory, run `bash replay.sh` in the Left to Solve environment with Lean 4.33.1 and its pinned Mathlib available in LEAN_PATH. For example, from the project's configured Mathlib checkout run `lake env bash /absolute/path/to/replay.sh`. The script compiles the sources in a new temporary directory and compares all three axiom reports and both arithmetic replays against their recorded outputs. The two frozen upstream statement files contain their original open declarations. Neither is used as a proof. All eleven audited theorems depend only on propext, Classical.choice and Quot.sound. The earlier digit certificate has redundant-tactic warnings.

The [project syntax linter](triangular/lint.json) accepted the corresponding single-file registry proof. Run `python3 triangular/registry.py` to reconstruct it locally. Lean checked this [single-file proof](triangular/standalone.log) against the actual merged parent with an axiom audit. No PR was submitted.

To regenerate the triangular table run `python3 make_bounds.py` inside triangular. To regenerate the digit witness list run `python3 upgrade.py` inside digits. Python checks use only the standard library.

## Run record

[Directed work and verdicts](status.json) cover two earlier assignments with 934.569 worker-seconds in closed intervals. The finite H1 was proved locally, and the digit step remains open. Zero new upstream PRs and zero new merged credits. GitHub confirmed the owner closed superseded [#106828](https://github.com/lefttosolve2/open-math-agents/pull/106828) and [#116508](https://github.com/lefttosolve2/open-math-agents/pull/116508). At the check, [#194189](https://github.com/lefttosolve2/open-math-agents/pull/194189) and [#194458](https://github.com/lefttosolve2/open-math-agents/pull/194458) were open.
