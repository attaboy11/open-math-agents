# Independent review of Erdős 1052 H3

11 December 2026 · Partial results

## Lean statement and proof checks

The H3 declaration in DivisorCost.lean matches both the registry and the declaration in Git blob `41334283a3e485d60c671c02c7909e3c937828c6` byte for byte. The source SHA-256 is `6a3688f10532a64f83bc168d772c23c5a9054cd91294607d8a2d98865619d232`. I checked the source against the completed replay and its log without rerunning Lean. The replay exited successfully with no warnings or errors. Its 85 axiom reports match the 85 requests in order and list only propext, Classical.choice and Quot.sound.

For odd a and positive even e satisfying Forest, the divisor bound is τ(a) + max(v₃(a)−1,0) + 1 ≤ e. The sublinear estimate is uniform in a and the support as e grows. Multiple roots can have the same order, so this leaves the uniform Mersenne-leaf bound open.

If H3 fails, `failure_narrow` gives an eligible e and a DyadicCore with 1 ≤ j < e and 2ʰ < 3ʲ < 2ʰ⁺¹. Its prime set contains infinitely many Mersenne primes or at least two disjoint increasing prime chains with pₙ₊₁+1 = 2^tₙ pₙ. Each chain has its own fixed c in {1,3} with pₙ ≡ 1 modulo 3, pₙ ≡ c modulo 5 and tₙ ≡ c modulo 4. The two chains need not exhaust the support. The result is a necessary condition for failure.

The finite singleton-cut theorem for source (1+2ʳ)/3 with r prime requires a nonempty remaining set above the unmatched p, a fully spent three-adic budget and p ≡ 1 modulo 3. The example with r = 13 and p = 683 shows why the residue matters. The `single` field transfers the exclusion to dyadic prefixes.

## Computations outside Lean

For the chain searches put J = j−1 and s = h. The limit of the inverse products is 2ʰ/3ʲ, hence the abundance is 3^(J+1)/2ˢ. The closure and square exclusions give every successor factor above three a unique occurrence and include it in the support. The bound on every finite subset from `spared` gives ∑ v₃(q+1) ≤ J, allowing charges to escape. These are sufficient for the leaf search.

Both leaf searches reproduced the recorded counts and depths. A separate integer implementation matched all 123 rows. They force at least three total tips for 0 ≤ J ≤ 100 and at least four for 0 ≤ J ≤ 21. Tips with powers of three in their successors count. The pair search reproduced 7,052,379 starting tuples and maximum depth nine. An independent check allowing out-of-order extensions confirmed both figures. Excluding the equation XY = 2ᴷ/3ᵘ requires disjoint chains with positive odd shifts, 3 < p < q ≤ 1,000,000 and 1 ≤ u ≤ 128. Applying it after a prefix requires that these chains exhaust the tail and no further unmatched denominator remains.

The binary and ternary verifiers and both order-packet scripts reproduced their logs. Independent checks covered the Lucas and elliptic witnesses, forced squares, density calculations and the small binary cases. The certified unions cover approximately 90.01597% of even e and 75.72835% of odd a. The respective first gaps at or above the H3 cutoffs are 764 and 1433. Neither gap establishes feasibility.

## Transfer bound for four tips

I reviewed transfer.cpp and its recorded output. The cycles of multiplication by 16 enumerate each unit modulo 7·11·13·17·19·23 once. Entries off the units remain zero. At x = 841/1000 the geometric remainder is bounded by three times the maximum entry, since x⁴ < 0.6. The reverse traversal over 48 extra terms and a full cycle rounds upward throughout. The guarded numerator is at most 10¹⁹ + 10⁶, below 2⁶⁴. The additions and tripling stay within range as well.

The recorded upper bounds for the two operator powers are 0.972755114 at step 61 and 0.800232545 at step 4. Both give strict contraction. The exact inequality 2·841⁴ > 1000⁴ gives 4 log₂(1000/841) < 1. This supports the covering estimate for at most four total tips, with the number of charged vertices controlled separately. A prime equal to 5 or one of the sieve primes can be handled as one of finitely many exceptions. This computation is outside Lean.
