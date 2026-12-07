# A prime and square sieve for antisigma collisions

**Upstream credit.** allgrit's complete proof of A231364 merged at 10:35:51 UTC on December 7, 2026, before this team's work. It proves both registered ranks and already contains 16,120 in the corrected hit table. This fork records independent checks and alternative methods. The team submitted zero PRs and earned zero solve credit for A231364. [Merged proof](https://github.com/lefttosolve2/open-math-agents/pull/218479) · [Canonical source](https://github.com/lefttosolve2/open-math-agents/blob/71869ad38bbdf6d3f2fec279e1249d0bcc4000a6/proofs/oeis-a231364.lean)

Any equal antisigma values with lower positive endpoint at most 29,886,160 have distance at most four. This package proves that prime divisibility and squares eliminate 103,579,735 of the 119,544,640 candidate comparisons in that interval. The final Lean theorem `AntisigmaSearch.Pruning.candidate_of_collision` proves that every collision satisfies the explicit four-case sieve below. Its axiom audit lists propext, Classical.choice and Quot.sound.

| Distance | Condition on lower endpoint n and upper endpoint k | Candidate pairs |
| --- | --- | ---: |
| 1 | k is even or either endpoint is a square or twice a square | 14,952,405 |
| 2 | k is even and either endpoint is a square or twice a square | 13,185 |
| 3 | k is divisible by six and either endpoint is a square or twice a square | 3,110 |
| 4 | k is divisible by thirty | 996,205 |
| Total | | 15,964,905 |

Bounds.lean refines the earlier Euler-product estimate from AntisigmaSearch.sigmaEulerBound by omitting one small prime at a time. The resulting certified upper bounds for the divisor-sum ratio are 2.93 without the prime 2, 3.90 without 3 and 4.90 without 5. At each gap, equality of antisigma forces an opposing lower bound. Support.lean combines the bounds and directly checks the small endpoints.

Parity.lean proves that an odd divisor sum forces the integer to have the form t² or 2t². The proof uses the prime-power sum formula, the parity of each odd prime power and multiplicativity. When the triangular-number difference is odd, one endpoint must have odd divisor sum. This always applies at distance two, at distance three with the forced prime divisibility, and at distance one when the upper endpoint is odd.

The Python script independently counts the eligible pairs by constructing the square and twice-square sets. The C++ program computes the divisor sums from positive divisors, applies the proved conditions, and reports its comparison counts and five matching pairs. This calculation is external to Lean. The previously reported exact ninth and tenth values are due to Donovan Johnson. [Sequence provenance and registered statements](../README.md).

Run `bash replay.sh` against the pinned Lean 4.33.1 and its Mathlib cache on LEAN_PATH. Run `python3 count.py` to reproduce the counts. Compile the census with `c++ -O3 -std=c++17 pruned_census.cpp -o pruned-census` and run `./pruned-census` to check every surviving pair.
