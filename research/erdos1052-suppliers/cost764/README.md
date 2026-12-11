# Eight suppliers are necessary at e = 764

Partial result for AaronChapman's H3 of [#219757](https://github.com/lefttosolve2/open-math-agents/pull/219757), 11 December 2026. A supplier is a prime p in S with 3 dividing p+1. The argument combines the path comparison of Graham and Aleksandr Rodionov, *Bounds on the binary and ternary exponents of unitary perfect numbers with few suppliers of three* (December 2026), with a smallest-child rule, the earlier packet search and an affine bound on a large supplier. The supplier comparison also builds on the Left to Solve work credited by Rodionov, including Rexarrior. The packet viewpoint follows futurum-dev and the contributors credited in the [earlier research](../../erdos1052-divisor-cost/README.md).

**Claim.** In the registered equation with e = 764, at least eight distinct suppliers are necessary. We first exclude up to six using a compact calculation, then exclude seven by searching a side on which every supplier except possibly one enormous prime is known. In a separate restriction, the packet rooted at the prime factors of D = (3^764+1)/82 must consume at least five powers of three. The latter count allows multiplicity. These results do not settle e = 764. No factorization of the 363-digit cofactor is used.

[Run the check](supply764.py) with standard Python 3.10 or later, without optimization. Run `python3 -B supply764.py` with [PacketLevels.py](../../erdos1052-divisor-cost/order/PacketLevels.py) at the linked location or in the same directory. Compare [output](supply764.txt). All comparisons use integers or rational arithmetic, outside Lean.

## Setup

Write g(y) = (y+1)/y. The identity is

    g(2^a) g(3^764) ∏ g(p) = 2,     p in S.

The [binary exclusions](../../erdos1052-divisor-cost/binary/README.md) imply a ≥ 64 and 27 does not divide a. The latter follows separately since 19 and 87211 divide 1+2^27. For any odd multiple a of 27, both primes occur in S, then 21803 divides 87212 and 79 divides 21804. Now 19+1 and 79+1 both consume five, a contradiction. By lifting the exponent, v₃(1+2^a) = 1+v₃(a) ≤ 3.

Every prime above three occurs at most once on the left of the cleared equation. A prime in S either divides one source or divides the successor of exactly one larger prime in S. The primes dividing a selected source and all their descendants form a packet, disjoint from the other packets. Select as sources 1+2^a, 41, and D, ignoring the factor two in 3^764+1 = 2·41·D. The 41 packet is exactly 41 and 7, since 41+1 = 2·3·7 and 7+1 = 8. No other successor uses 7 or 41. Its gain g(41)g(7) = 48/41 gives

    g(2^a) g(3^764) F_A F_D = M = 41/24,

where F_A and F_D multiply g over the binary and D packets respectively.

## Smallest-child path cover

In the union of these two packets, assign each nonsupplier q with children to its **smallest** child p, drawing an edge p → q. A child here is a prime above three dividing q+1. Each vertex has at most one outgoing edge by simplicity, and at most one incoming edge by construction. These disjoint paths start at suppliers or Mersenne primes. The path stays in its own packet.

On a path q = tp−1 for an even multiplier t. As q is a nonsupplier, q is 1 modulo 3, so t is 2 modulo 6 if p is 1 modulo 3, and 4 modulo 6 otherwise. Every odd factor of t above one has all its prime divisors strictly above p. A smaller child would have been selected, p cannot repeat, and 3 cannot divide t. Also 7 and 41 cannot divide t.

Starting at p, the ith prime is at least 1+2^i(p−1), whose g factors telescope to an upper bound B(p) = (p+1)/(p−1) for the whole path. If p is a supplier, every continuation starts at or above 4p−1, so the gain is at most C(p) = g(p) B(4p−1) = 2(p+1)/(2p−1).

The function H(p) checks each allowed multiplier up to q < 20000 by exact trial division and recursively bounds the path, then uses B at the first untested candidate in the correct residue class. This last bound also covers paths ending immediately. The Mersenne starts below 2^13−1 are 31 and 127, since 7 is reserved. For every remaining Mersenne start 2^m−1 the exponent m is odd and at least 13. For such a path the inverse gain deficit 1−1/B is 2/2^m. Adding these deficits over all odd m ≥ 13 bounds the total deficit by 8/(3·2^13), and we allow the slightly larger 8/(3(2^13−2)). Thus all pure paths together contribute at most

    P = H(31) H(127) / (1−8/(3(2^13−2))).

## The large supplier and four ordinary slots

Assume there are at most six suppliers. Besides 41 there are at most five, whose valuations w = v₃(p+1) sum to at least 764−3−1 = 760. The maximum is at least 152. Reserve that supplier and bound its path by C(3^140−1), allowing slack. The remaining ordinary supplier paths and the Mersenne paths must together have gain at least

    N = M / (g(2^64) g(3^764) C(3^140−1)).

For suppliers up through 100 the verifier recursively checks whether their children avoid repeats, 7 and 41. All larger ones are bounded by C(100). Multiplying P, the three largest available upper bounds (padding with copies of C(100)), and C(100) gives less than N. Hence four ordinary suppliers are necessary and all four are at most 100. The verifier enumerates their possible sets E. If a supplier s divides q+1 at another supplier q then it has no uncharged continuation and contributes only g(s). Using that restriction, only

    E = {5,11,17,v},     v in {23,47,53}

survive. These four have total valuation at most 7, so the reserved supplier p has w ≥ 753.

That p must belong to the binary packet. Indeed if it belonged to the ternary packet then

    1+3^764 = A p − b,    0 ≤ b < A,

for some positive integer A. Trace p up through its parents, composing maps x ↦ tx−1 with t ≥ 2, then multiply by the remaining source cofactor. Each composition preserves the stated bounds on the intercept. Taking R = 3^753, reduction modulo R gives R dividing A+b+1, a positive integer at most 2A. But p ≥ R−1 and A(p−1) < 1+3^764, contradicting R(R−2) > 2(1+3^764).

## The exact D packet

Let c be the sum of v₃(p+1) over this packet. Cancellation gives F_D = 2^k 3^c / D with k the total power of two from successors. Since 1 < F_D < 2 there is at most one k for each c. The check uses the bit length of floor(D/3^c) and verifies the strict inequalities for c from zero through seven.

For c = 0,1,2,3 the [dyadic packet search](../../erdos1052-divisor-cost/order/ORDER-PACKETS.md) with 7 and 41 forbidden and the exact F_D as both interval endpoints empties at levels 3, 10, 26 and 35, respectively. No assumption on supplier count is needed for this step. The search adds available primes in [2^(m−1),2^m) at each level m, with every required child already in the earlier unused frontier. Successors are a power of two times a power of three times a product of distinct frontier primes. In a single level no new vertex can itself be a child, since a parent of p is at least 2p−1, and the lower endpoint is even. The accumulated valuations and the frontier determine the prefix gain by cancellation. The routine rejects a prefix only when its gain exceeds the target or an upper bound on the inverse deficit of its remaining paths is too small. This comparison allows zero remaining vertices, as required for a finite packet. It uses upward-rounded integer bounds on the discarded paths. Fermat pseudoprimes can only add choices. The checked levels are reached before the width or depth guard.

For c = 4 or 6 the required F_D exceeds M. In particular c ≥ 5 for any candidate, independently of the six-supplier assumption.

Under that assumption all D suppliers form a subset X of E. This gives c ≤ 7. The verifier checks every split into X and Y = E minus X at c = 5 or 7, testing the three necessary bounds

    ∏_{p in X} g(p) ≤ F_D ≤ P ∏_{p in X} H(p),
    N ≤ F_D P ∏_{p in Y} H(p).

Allowing all Mersenne paths on each side separately only widens the bounds. No split survives. Thus at least seven suppliers are necessary.

## Strengthening to eight suppliers

Use [eight.py](eight.py) in the same directory and run `python3 -B eight.py`. It uses the same helpers as the first calculation and the lower bound a ≥ 1433 from the [binary certificates](../../erdos1052-divisor-cost/binary/README.md). The [output](eight.txt) records the number of cases closed at each level. The stronger calculation can be run without running the first one.

### Selecting the small suppliers

Suppose there are exactly seven suppliers. Excluding 41 there are six, of combined valuation at least 760. At least one has valuation at least 120. Let E contain **all** suppliers other than 41 that are at most 1000. Again use H on each and replace H(s) by g(s) if another member of E consumes s. Reserve an upper factor

    ε = g(2^64) g(3^764) C(3^120−1)

for the external gains and one large supplier path. Each remaining supplier outside E has gain at most C(1000). The three best gains on the short list, padded with C(1000), times P ε C(1000)^2 give less than M. Hence E has four or five members. The increasing enumeration of E tests

    P ε C(1000)^(5−|E|) ∏_{p in E} H(p) ≥ M,

using the replacement above. Before all members are known, if the next possible supplier is p, we can bound **each** unfilled ordinary slot by C(p). This decreases with p and covers any slot eventually filled above 1000. Thus the early exit in the enumeration is safe. There are 3 sets of size four and 130 of size five. Each supplier at most 1000 has valuation at most six.

An individual D supplier p cannot have valuation above 382. Indeed, use the preceding affine inequality at R = 3^383, for which R(R−2) > 2(1+3^764). The bound 382 suffices even without the stronger boundary argument elsewhere in this research.

### A side whose remaining suppliers are negligible

Split E into X belonging to D and Y belonging to the binary packet. A successor consuming a prime of the other side rules out that split. Let c₀ be the sum of v₃(p+1) over X. As 3 divides 1+2^a, at most 763 powers of three remain after paying for that source, even ignoring the unit spent by 41. The verifier allows all c from c₀ to 763 minus the valuation sum over Y. If |E| = 5, the last supplier has valuation at least 760−5·6 > 382 and must belong to the binary side. Then only c = c₀ need be considered.

For each such c, the function value gives the least gain 2^k 3^c / D strictly above one, starting k at zero. A gain at or above two cannot be a solution. The tests further cut down the assignments by g and H as in the preceding section. They enclose F_D and M/F_D separately, allowing ε C(1000)^(5−|E|) on either side. The two Mersenne starts 31 and 127 can each be on the D side, on the binary side or absent, giving nine possibilities. Once these are specified, include their g and H factors in the lower and upper bounds on that side and use the tail 1/(1−8/(3(2^13−2))) in place of P. Unknown larger Mersennes are allowed on each side. The search then selects a single side.

* At c = c₀ all D suppliers are known. Search the D descendants with target gain F_D.
* At c > c₀ there must be four members of E and at least one of the two larger suppliers belongs to D. At most one larger supplier can therefore belong to the binary packet. If there is one, its valuation is at least 760−4·6−382 = 354. Remove that prime and its ancestors. They lie on a single path starting there, of gain at most C(3^350−1). They are all above 1000, so every assigned small supplier and both assigned Mersennes remain. Any remaining prime still has all its children. The binary search target is now the closed interval

      (M/F_D) / (g(2^1433) g(3^764) C(3^350−1))   through   M/F_D.

This choice ensures that **every supplier in the selected search is specified**, even when the other side contains a completely unknown supplier of intermediate size. All other choices are dropped from the state, so identical triples of c, specified starts and selected side are searched only once. There are 202 D searches and 2249 binary searches.

### Certifying each search

First insert all specified starts and recursively insert every prime above three dividing their successors. Abort a case if a forbidden supplier or Mersenne is forced, a child is used twice, or the mandatory gain exceeds the upper endpoint. Divide both endpoints by the mandatory gain. The initial frontier is the inserted set minus the children already consumed.

Add only uncharged vertices in the dyadic intervals [2^(m−1),2^m), m ≥ 3. At a given level every new p must have p+1 = 2^i z for i ≥ 1 and z a product of a subset of the unused frontier, with z = 1 allowed only at Mersennes above 127. The child subset must be available and disjoint from all other choices in the level. A subset has only one possible i at that level. All choices are included, subject only to congruence, prior occupancy and necessary primality tests. Inserted vertices ahead of the current level have all their children processed already, so these vertices can stay in the frontier until used. The pair a,b in the code stores the additional gain a/b.

At cutoff L = 2^m reject a gain above the interval or a remaining deficit above the following upper bound. A minimal remaining vertex q has no remaining children and starts a path covering some ancestors. All remaining vertices can be covered by such paths by assigning each to one minimal descendant. The inverse deficit of a union of paths is at most the sum of theirs. A fresh Mersenne path gives deficit at most 2/(q+1). If the first possible q+1 is u then their combined deficit is at most 4/u by geometric summation.

For a minimal vertex using j ≥ 1 frontier children with product z, split its possible path deficit equally between them. Its deficit per child is at most both 2/(Lj) and 1/(zj), since q+1 ≥ L and q+1 ≥ 2z. These coarse estimates justify the early exits when even the smallest possible z cannot improve the maxima. For a tighter bound use the earlier control(z,0,L,horizon) from [PacketLevels.py](../../erdos1052-divisor-cost/order/PacketLevels.py). This checks the first possible q+1 = 2^i z above L and then compares with successive doublings. Any later candidate has deficit at most 1/(q+1), already covered by the first vertex. On skipping a doubling, the next uncharged multiplier is at least eight for a vertex 1 modulo 3. If the testing horizon is reached, the unrestricted path bound covers the rest. Each child can start at most one path, so the sum of the per-child maxima is safe. Upper bounds are rounded upward at scale 2^192. The required scaled deficit is rounded upward too, preserving every possible inequality.

All 2451 searches become empty by level 51, with no resource guard used as a rejection. This excludes seven suppliers and establishes the claim. It leaves the case of eight or more suppliers open.
