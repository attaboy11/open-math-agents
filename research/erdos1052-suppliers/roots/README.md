# Erdős 1052 H3 · Descent at minimum ternary cost

11 December 2026 · [Lean extension](WagstaffDescent.lean) · [Axiom audit](audit.log) · [Parent reduction](https://github.com/lefttosolve2/open-math-agents/pull/219757)

**H3 remains open.** This is a necessary condition for failure of H3. It concerns a selected family of prime packets. It makes no assertion that every support avoids every large Wagstaff prime.

## Result

Write Aₛ = 1 + 2ˢ and Qₛ = Aₛ/3 for odd s. A Wagstaff prime means a prime of the form Qₛ. A packet of cost j is a finite set T of primes above three satisfying

    Aᵣ ∏(1+p) = 2ᵏ 3ʲ ∏p,    p in T.

The new theorem `failure_selected` says that if the registered bound fails, there are fixed integers e, j, h, N with 0 < j < e and 2ʰ < 3ʲ < 2^(h+1), and arbitrarily large prime exponents r with such packets for k = r−h. Each chosen packet lies in a genuine finite forest for the same e and has all the following properties.

* Qᵣ is composite. It has distinct prime divisors p and q in T, both congruent to 1 modulo 2r with −2 of order r, and p congruent to 3 modulo 8.
* Every vertex v in T satisfies 3v(2r+1) ≤ 1+2ʳ for r > 3.
* For every s ≥ N, no vertex v in T satisfies 3v = Aₛ. For every odd s ≥ N, no successor 1+v is divisible by Aₛ.

The first two items use `Moving.root_pair` and `Moving.vertex_ceiling` on the selected packets. The cutoff N is existential. This advance does not exclude Mersenne primes 2ᵐ−1, which are the leaves counted by H3.

## Proof

Choose the smallest cost j permitting an unbounded family of odd indices of binary packets inside forests at fixed e. Such families exist on failure of H3 by the earlier large-index result and packet splitting. A large composite index has a large proper divisor. The corresponding subpacket would cost strictly less, since the quotient costs at least one by `Packet.jump_cost`. Hence every sufficiently large index at the minimum cost is prime.

If Qᵣ is prime, its successor satisfies 3(1+Qᵣ) = 4Aᵣ₋₂. Deleting that prime from a packet lowers the index by two, preserves j, and removes no Mersenne leaf. Two successive deletions would give three large primes r, r−2, r−4, one divisible by three. This proves that composite Qᵣ occur for arbitrarily large r at the minimum cost. The root pair and vertex ceiling then follow by squarefreeness, the order test for −2, and Qᵣ ≡ 3 modulo 4.

To exclude an internal Wagstaff prime p = Qₛ, take its descendant packet V. In the packet with Qᵣ as source there are only j−1 units of ternary cost available. Restoring a factor of three to the source p makes V a binary packet at s of cost at most j. For large s this forces equal cost and equal dyadic shift. Likewise a successor divisible by Aₛ would give a packet costing at most j−1, an immediate contradiction.

For the internal case, the vertex ceiling gives s+4 ≤ r. Put R = T minus V and δ = 1−∏ q/(q+1) over q in R. The ratio of the two normalized products gives

    3pδ = 1−2^(s−r),    15/16 ≤ 3pδ < 1.

Every q in R therefore satisfies q+1 > 3p. The earlier singleton obstruction excludes p ≡ 1 modulo 3. In the remaining case p ≡ 2 modulo 3, the equation 3p = Aₛ gives p ≡ 4 modulo 7. No successor in R can contain an odd prime outside R other than p, since all ternary cost is already accounted for. If q in R has p dividing q+1, then q+1 ≥ 24p. Indeed the only smaller even multipliers consistent with the residues modulo three are 4, 10, 16, 22. Multipliers 10 and 22 would supply 5 or 11. Multiplier 16 would make q divisible by 7. Multiplier 4 would give another internal Wagstaff prime Qₛ₊₂ congruent to 1 modulo 3, already excluded.

The endpoint estimate bounds the contribution through this possible parent by 1/(12p). Every remaining tip in R is a Mersenne prime of odd exponent at least s+2. A geometric sum gives

    δ ≤ 1/(12p) + 8/(3·2^(s+2)).

Multiplying by 3p gives an upper bound 1/4 + (2/3)(1+2^(−s)), strictly below 15/16 for s ≥ 6. This is the contradiction.

## Replay and credit

The extension is built on the [signed DivisorCost.lean source](https://github.com/attaboy11/open-math-agents/blob/ba4e29c7f5c7280639225d7496a32cd7408fa26a/research/erdos1052-divisor-cost/DivisorCost.lean). In the pinned Lean 4.33.1 environment with the same project Mathlib, put a copy named Full.lean in the same directory as WagstaffDescent.lean and run

    lake env lean -j1 -o Full.olean Full.lean
    lake env bash -c 'LEAN_PATH="$PWD:$LEAN_PATH" lean -j1 WagstaffDescent.lean' > replay.log
    diff audit.log replay.log

The H3 statement is AaronChapman's third step of #219757. The packet decomposition, endpoint comparison, singleton obstruction and earlier contributor credits are in [the previous archive](https://github.com/attaboy11/open-math-agents/tree/ba4e29c7f5c7280639225d7496a32cd7408fa26a/research/erdos1052-divisor-cost). This extension includes the private finite subset endpoint argument again under fresh names so that it can import the earlier file unchanged. No priority claim is made.
