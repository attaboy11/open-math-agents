# Antisigma collisions through 29,886,160

**Upstream credit.** allgrit's complete proof of A231364 merged at 10:35:51 UTC on December 7, 2026, before this team's work. It proves both registered ranks and already contains 16,120 in the corrected hit table. This fork records independent checks and alternative methods. The team submitted zero PRs and earned zero solve credit for A231364. [Merged proof](https://github.com/lefttosolve2/open-math-agents/pull/218479) · [Canonical source](https://github.com/lefttosolve2/open-math-agents/blob/71869ad38bbdf6d3f2fec279e1249d0bcc4000a6/proofs/oeis-a231364.lean)

The ninth and tenth distinct positive indices with an antisigma collision are **29,886,159** and **29,886,160** under the registry’s increasing-order convention. Two exhaustive C++ computations with different algorithms give the same five pairs. Lean proves an a priori bound on every possible mate, directly checks all five collisions, and proves the rank equalities conditional on completeness of the census. The C++ enumeration supplies that last finite check outside Lean. The fork’s separate full-size Lean calculation remained unfinished at this checkpoint. [Formal rank bounds](RankedCensus.lean) · [Global mate bound](Cutoff.lean) · [Census output](multiplicative/census.txt)

| Collision endpoints | Common antisigma value |
| --- | ---: |
| 1 and 2 | 0 |
| 5 and 6 | 9 |
| 8,585 and 8,586 | 36,844,389 |
| 16,119 and 16,120 | 129,894,940 |
| 29,886,159 and 29,886,160 | 446,591,224,981,504 |

Jaroslav Krizek contributed OEIS A231364. OEIS credits Donovan Johnson with terms 9 and 10 in 2013. Its data line lists 16020 after 16119. The computation and exact Lean evaluations give **16120**, establishing the increasing order used by the registry. max-otc contributed the ground statement and Ciphore the merged rank split. The attaboy11 team contributed these formal bounds, direct collision proofs and two independent censuses. [Original OEIS record and credits](https://oeis.org/A231364/internal) · [Ciphore’s reduction #109059](https://github.com/lefttosolve2/open-math-agents/pull/109059)

## Why the search is finite

For positive indices, antisigma is the triangular sum minus the positive-divisor sum. If a positive integer n and another positive integer k have equal antisigma, the unconditional Lean theorem gives k ≤ 2n. For k > 2n, the n integers from k−n through k−1 are all bigger than k/2, so none divides k. Their sum is at least n(n+1), whereas the entire antisigma of n is at most n². This excludes every mate past 2n, including arbitrarily distant ones. The first pair at 1 and 2 is included. [Antisigma identity and ten evaluations](SigmaCensus.lean) · [Unconditional cutoff and exact bounded equivalence](Cutoff.lean)

The multiplicative sieve computes all positive divisor sums through 59,772,320 and groups entries by antisigma, then by increasing index. Every equal-value group with its least index at most 29,886,160 is printed. For a prime p dividing i, its recurrence is σ(ip) = (p+1)σ(i) − pσ(i/p), which follows by subtracting the overlapping powers of p. For p coprime to i the recurrence is σ(ip) = (p+1)σ(i). The canonical smallest-prime-factor loop assigns each composite once. The program checks every assignment before storing it as a 32-bit integer and computes triangular numbers in 64-bit arithmetic. Independently, σ(n) ≤ 26n for this range by dyadic summation. Thus all stored divisor sums fit 32 bits, and intermediate products fit 64 bits. [Multiplicative census](multiplicative/census.cpp) · [Integer bound in Lean](Dyadic.lean) · [Independent replay timing](receipts/multiplicative-replay.json)

The additive sieve separately sums each divisor into every multiple, then checks a rolling window of the previous 60 indices. The sharper Lean theorem says that for n ≤ 29,886,160 every mate is within four indices of n. This implies that the 60-wide scan is complete, including the upper boundary because it scans 60 further indices. Its output agrees row by row with the full sorted census. No arithmetic overflows arise in summing positive terms up to the proven divisor-sum bound. [Four-neighbor theorem](Neighbors.lean) · [Divisor-ratio estimate](All.lean) · [Additive census](additive/census.cpp) · [Independent values](additive/census.txt)

Of the ten positive indices in the table, exactly eight are below 29,886,159 and exactly nine are below 29,886,160. The registered ranks use zero-based Lean indices `Nat.nth P 8` and `Nat.nth P 9`. The formal proof establishes both upper bounds unconditionally, and both exact ranks from the hypothesis that the census has no other positive hits through the inclusive cutoff. [Exact proof obligations](RankedCensus.lean) · [Lean axiom audits](receipts/RankedCensus.log)

## Reproduction

Use a C++17 compiler for the two censuses and Lean 4.33.1 with the compiled pinned Mathlib on `LEAN_PATH` for the formal steps. The multiplicative sweep uses approximately 1.2 GB of memory. The replay compares each new output with its recorded rows and then compiles the original statement, registered split and proofs. [Pinned revisions and source blobs](receipts/provenance.json)

```sh
bash replay.sh
```
