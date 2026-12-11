# Mandatory long shifts on one type of prime chain

For the restricted rays in the Erdős 1052 H3 follow-up of 11 December 2026. The eventual shift classes 1 and 3 modulo 4 come from the earlier Lean proof of `failure_narrow`. The bounds here are new deductions for this follow-up, outside Lean. They do not exclude a pair of infinite rays with a rational product.

Let p₀,p₁,… be primes above three with pᵢ₊₁ = 2^(tᵢ) pᵢ − 1 for positive integers tᵢ. The first bound holds even for a finite chain.

1. In **every 13,360 consecutive shifts starting from a prime above 19** at least one shift is outside the two classes 3 and 7 modulo 32,760.
2. If all sufficiently late shifts are 3 modulo 4, then every sufficiently late block of 13,360 shifts contains a shift at least 11. Every sufficiently late block of five shifts contains one at least 7. Also

       liminf (t₀ + … + tₙ₋₁)/n ≥ 13/3 + 4/(3·13132).

These restrictions apply to each ray separately, regardless of the other prime branches or the amount of ternary cost. The arithmetic uses only integer congruences. Run `python3 ray_check.py` with Python 3.9 or later and compare the output with [ray_check.txt](ray_check.txt). The [script](ray_check.py) uses no external library or downloaded data.

## The finite graph

Suppose a block has all shifts 3 or 7 modulo 32,760. Put M = 7·11·13·17·19 = 323,323. Modulo M, 2^360 = 1 and 360 divides 32,760. The vertex for each prime in the block is its residue x. The two possible transitions are x ↦ 2³x−1 and x ↦ 2⁷x−1, modulo M.

For a starting prime above 19, all the vertices are units modulo M. From any smaller prime, one such shift already gives a prime above 19, so 13,361 shifts suffice without the condition on the starting prime.

Delete from the units every vertex without a predecessor or without a successor within the current set, simultaneously. A walk in the units survives d such rounds after removing d vertices at each end. This follows by induction since both neighbors of each retained vertex survived the preceding round. The 207,360 vertices stabilize at 39 vertices after 116 rounds. The remaining graph consists of cycles with constant label 7 of lengths 1, 3, 8 and 24, and one cycle with labels 3,3,7. This is the first calculation in the script. In particular no switch between these cycles can occur in the surviving walk.

For a word w of shifts with sum s, reduce the walk modulo 2^s−1 and include the phase in w in each state. For w=(7) the modulus is 127, and for w=(7,3,3) it is 8191. In both cases s divides 32,760, so the projected shifts are exactly the specified labels. Starting at residue and phase both zero visits every state before returning. The longest runs avoiding residue zero have 126 and 13,128 vertices respectively, as verified in the second calculation. All vertices in the surviving walk have prime values larger than 8191 by the elementary growth pᵢ ≥ 1+2ⁱ(p₀−1). They must avoid residue zero. Therefore a block starting above 19 contains at most 116+13,128+116 = 13,360 vertices, or 13,359 shifts.

## The average shift

Discard a fixed initial segment so that every prime exceeds 8191, its predecessor exceeds 7 and every shift is 3 modulo 4. Write x,y for the residues of consecutive primes modulo 7. Both belong to {1,2,3,4,5} because a successor plus one is a power of two times the preceding prime. Write t=3+4a. Then y≡2ᵃx−1 modulo 7, and

    d = 3a − (y−x+1) ≥ 0.

Indeed a ≥ 2 gives positive slack since y−x+1 ≤ 5, while for a = 0 or 1 direct enumeration gives precisely the following edges with zero slack.

    2 → 1, 3 → 2, 4 → 3, 5 → 4   with label 3
    3 → 5                         with label 7

At most four 3 labels can be consecutive. In a zero-slack walk at most two initial edges precede entry into the cycle 3 → 5 → 4 → 3, and at most two final edges follow an exit. The cycle labels repeat 7,3,3. By the modulus 8191 calculation a stretch following these labels has at most 13,127 edges. Every 13,132 consecutive shifts therefore contribute at least one unit of slack. Over n transitions starting at index k, telescope to get

    3∑t = 13n + 4(xₖ₊ₙ−xₖ) + 4∑d ≥ 13n − 16 + 4 floor(n/13132).

The stated average follows, unaffected by the discarded segment.
