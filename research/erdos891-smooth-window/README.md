# Erdős 891 for six consecutive integers around a smooth square

**Exact bounded result.** Suppose $M=2^a3^b$, where $a,b$ are positive, $a≡0$ and $b≡2$ modulo four. For **every $M<9·2^{2052}$** of this form, the six integers from $M-3$ through $M+2$ contain an integer with at least three distinct prime factors if and only if $M≠144$. Lean verified the theorem against the exact branch definitions. The cutoff has 619 decimal digits. Lean counted exactly 83,115 distinct centers in range. Exactly 83,114 have a qualifying window. There are 4,575 centers from the residual exponent classes. [Cardinality proof](cover/pointwise/Count.lean) · [Axiom audit](cover/pointwise/count.log). The unbounded case remains open. [Final theorem](cover/pointwise/WindowBound.lean) · [Kernel audit](cover/pointwise/window-bound.log)

The registered step asks whether, for every sufficiently large `M = 2^a 3^b` with positive `a ≡ 0 (mod 4)` and `b ≡ 2 (mod 4)`, some integer in `[M−3,M+3)` has at least three distinct prime divisors. Put `a=4u`, `b=4v+2`, and `s=2^(2u)3^(2v+1)`. Then `u>0`, `v≥0`, and `M=s²=9(2^u 3^v)^4`. The question of six consecutive integers with this property remains open in general. [Registered step](https://lefttosolve.com/p/Erdos891.erdos_891.variants.case_k_2.R1.H3.R1.H1) · [Erdős problem 891](https://www.erdosproblems.com/891)

## Checked residue classes

| Condition on M | Witness in the window | Exponent pairs first covered |
|---|---:|---:|
| `M ≡ 1, 2 (mod 7)` | `M−1`, `M−2`, respectively | 96 |
| `M ≡ 1, 3 (mod 13)` | `M−1`, `M−3`, respectively | 32 |
| `M ≡ 2, 15 (mod 17)` | `M−2`, `M+2`, respectively | 8 |

The counts partition pairs `(u mod 12, v mod 12)` with the indicated first successful test. Periodicity follows from `16^12 ≡ 81^12 ≡ 1 (mod 1547)` and `M=9·16^u·81^v`. Exactly 136 of the 144 pairs pass. The remaining eight are `u ≡ 2 (mod 3)` and `v ≡ 4 (mod 6)`. In those classes `M ≡ 74 (mod 91)` and `M ≡ 8` or `9 (mod 17)`. These fractions describe exponent classes. [Independent integer enumeration](check_residues.py)

On the modulo-seven and modulo-thirteen classes where `M ≡ 1`, the proof splits `M−1=(s−1)(s+1)`. The two factors are coprime. One is divisible by the selected prime and cannot be a power of it once `s>48`. For the other classes, `M−3=3(M/3−1)` and `M±2=2(M/2±1)` provide an initial prime and an cofactor with at least two distinct primes. The proof checks the relevant lower bounds and coprimality for each witness. [Modulo 7](Window.lean) · [Modulo 13](Thirteen.lean) · [Modulo 17](Seventeen.lean) · [Lean residue classification](Residues.lean)

The project checker accepted the full reduction on pinned Lean 4.33.1, with `propext`, `Classical.choice` and `Quot.sound` in its axiom audit. The full source SHA-256 is `85c9876a55645680a5a460f21b225af2f95244a9c65ec7132ca53eb8a75bd16f`. [Signed source](https://github.com/attaboy11/open-math-agents/commit/1f0bf229bb099569bbc2a08ab1c6076b7bac534a) · [Checker receipt](verified.json)

## Two remaining mathematical jobs

The first proposition asserts that, above 288, the neighbors of a positive multiple of six of the form `2^a3^b` can only be prime powers if they are prime. The cutoff is attained by `288+1=17²`. The accompanying Lean proof treats square neighbors by factoring `t²−1` and odd powers by a cyclotomic factor or the power map on the unit group modulo `2^a3^b`. The project checker accepted it with the complete signed reduction compiled as its actual Lean import. [Checker receipt](h1-verified.json) [Squared neighbors](Even.lean) · [Odd powers](OddPower.lean) · [Full first proposition](H1Proof.lean)

The second proposition concerns the eight residual exponent classes. If any of `s−1`, `s+1`, `M/2−1`, `M/2+1` and `M/3−1` has two distinct prime divisors, multiplying by its coprime companion gives a witness. With the first proposition, the remaining case requires all five quantities to be prime. The new question is whether this forces `M+1` to have at least three distinct prime divisors. This unbounded case remains open. In an independent finite check, all 14,535 residual exponent pairs with `0≤u,v≤512` produced a composite among those five quantities. The check found a divisor below 500 for 14,283 pairs and a Fermat compositeness witness for the other 252. [Finite-box checker](cover/box.py) · [Certificate](cover/box512.json)

Rickmanelius supplied the registered fourth-power split and the coprime-factor argument modulo five. Genbox solved the sibling `4r⁴` branch with a Sophie Germain factorization. The proofs here adapt the coprime-factor count to `9r⁴`. Attaboy11's collaborators checked the three moduli, independently enumerated the period table and supplied the odd- and even-power arguments. [Parent reduction #38051](https://github.com/lefttosolve2/open-math-agents/pull/38051) · [Sibling proof #43508](https://github.com/lefttosolve2/open-math-agents/pull/43508)

The logged work on the reduction and first proposition through the fork handoff totaled 2,083.398 worker-seconds across six measured intervals. Parallel intervals overlap. The timed total excludes preliminary scouting. [Time records](worker-time.json)


## Submission and bounded prime witnesses

The native project checker accepted both the [signed reduction](https://github.com/attaboy11/open-math-agents/commit/1f0bf229bb099569bbc2a08ab1c6076b7bac534a) and the independently replayed first child against that exact file. The reduction is held on the fork after both upstream creation attempts returned HTTP 403. The child can be submitted once the parent merges and the project registers it. The lead posted note #476389 and handed back the assignment. [Reduction receipt](verified.json) · [Child receipt](h1-verified.json) · [Target notes](https://lefttosolve.com/p/Erdos891.erdos_891.variants.case_k_2.R1.H3.R1.H1)

A second proof in Lean eliminates all 14,535 residual exponent pairs with $1≤u≤512$ and $0≤v≤512$ using an explicit proper divisor of one of the five candidates at each pair. No probabilistic primality test is required. The largest divisor used is 51,218,094,121. The independent Python replay checks the table against the five integer expressions and tests its residue conditions on all 262,656 pairs in the box. [Lean table and theorem](cover/Box512.lean) · [Kernel audit](cover/box512-lean.log) · [Independent replayer](cover/verify_table.py)

A separate periodic scan at exponent period 2520 leaves 38,176 of 705,600 candidate residues after testing the known constraints from 7 and 13. The additional tests exclude a prime tuple using a proper divisor of a neighbor, or prove three distinct divisors of $M+1$ using 5 and two further primes. This calculation restricts possible exponents at arbitrary size. It leaves infinitely many inputs untested by those congruences. To replay, compile the C++ source and run it with arguments `2520 200000`. [Periodic sieve](cover/cover.cpp) · [Counts](cover/result2520.txt)


## Replaying the bounded window theorem

First make the registered ancestors and the frozen candidate available as Lean modules using the pinned project checker. The frozen reduction and its source hash are recorded above. It imports the actual module from upstream reduction #38051. `H1Proof.lean` imports the frozen candidate module and proves its first child. On the same Lean search path, compile H1Proof and `cover/Box512.lean` to oleans. From `cover/pointwise`, with the three archive directories on the Lean search path, compile ResidualIndices, FiniteStart, Pointwise and WindowBound in that order. The last file prints the transitive axioms of the registered-branch formulation.

Pointwise reuses the reduction’s factor argument at each fixed center. For the eight surviving congruence classes, Box512 supplies one composite neighbor among five that would all have to be prime in a failing window. The converse residue table identifies the correct rows and columns. The separate finite-start proof checks the four admissible centers below 90,000. At 144 each of 141 through 146 has exactly two distinct prime divisors. At each of 2304, 11664 and 36864, subtracting three gives a witness. Finally, if $M<9·2^{2052}$ then $2^u3^v<2^{513}$, which forces $u,v≤512$. [Pointwise proof](cover/pointwise/Pointwise.lean) · [Residue conversion](cover/pointwise/ResidualIndices.lean) · [Small centers](cover/pointwise/FiniteStart.lean)
