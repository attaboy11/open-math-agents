# The ninth supplier at e = 764

**Claim.** For H3 of AaronChapman's [#219757](https://github.com/lefttosolve2/open-math-agents/pull/219757), if e = 764 then S contains at least **nine distinct primes p with 3 dividing p+1**. This is a necessary condition. The existence of a support at e = 764 and the unrestricted H3 statement remain open.

This computation builds on the [eight-supplier proof](../cost764/README.md), including its credits to Graham, Rodionov and the earlier Left to Solve contributors. It uses the same prime forest, path bounds, arithmetic certificates and notation. Run `python3 -B nine.py` with standard Python 3.10 or later in this directory, with the neighboring cost764 directory in place. The script imports [eight.py](../cost764/eight.py), [supply764.py](../cost764/supply764.py) and [PacketLevels.py](../../erdos1052-divisor-cost/order/PacketLevels.py). Compare the [output](nine.txt). This is exact integer and rational computation outside Lean.

## What changes with eight suppliers

Assume eight suppliers in all, including 41 in its own packet with 7. Write A for the packet from 1+2^a and D for the packet from (3^764+1)/82. Their gains satisfy

    g(2^a) g(3^764) F_A F_D = M = 41/24.

For any supplier p put v(p) = v₃(p+1). Since the binary source contributes between one and three powers of three and 41 contributes one, the seven suppliers other than 41 have total valuation in [760,762]. At least one has valuation at least 100. Every D supplier has valuation at most 382 by the affine inequality in the preceding proof.

Take E to be all suppliers other than 41 at most 500, and n its size. Each has valuation at most five. The smallest-child path bound H and the decreasing bound C from the preceding proof apply. Multiplying the top three small gains (allowing C(500) as a substitute), three more C(500) factors, the Mersenne bound P and

    EPS = g(2^64) g(3^764) C(3^100−1)

gives less than M. Thus 4 ≤ n ≤ 6. There are 7−n additional suppliers above 500, called large here. The verifier lists E in increasing order with the earlier bounds. It rejects reuse of any member of E by two other members, and when a supplier's only outgoing edge is already consumed by a supplier, it replaces H by g. The multiplier

    eps = EPS C(500)^(6−n)

covers the source factors and all large supplier paths. The resulting numbers of small sets for n equal to four, five and six are 4, 78 and 734 respectively.

## Assigning the large suppliers

Split E into X in D and Y in A, with valuation sums dₓ,dᵧ. Assign each of 31 and 127 to one of the packets or neither. Denote the corresponding lists of small starts by x and y. As in the preceding enumeration, bounds on Mersenne paths above 127 can be allowed separately on both sides. Require the gains from g and H to be compatible both before and after the Mersenne split.

Let c be the full D valuation, so F_D = 2^k 3^c/D in the earlier notation. The argument for the eight-supplier bound already proved c ≥ 5 independently of supplier count. Its value determines k uniquely when the gain is possible. The code uses all such c with c ≤ 763−dᵧ, F_D < M, and compatible gain intervals. Define

    w = c−dₓ,   u = 760−dᵧ−c.

Then the large D suppliers have total valuation exactly w, while the large A suppliers have total valuation in [u,u+2].

Call a supplier huge when its valuation is at least 120. On a side where all its large suppliers are huge, delete them and their ancestors. All deleted vertices exceed the specified starts. Each removed supplier and the uncharged segment up to, but excluding, the next supplier have gain at most C(3^120−1). If several paths meet, allowing the shared vertices on both paths only increases that bound. The vertices remaining are closed under taking children. The total gain loss from removing at most three such paths, including the external factors when testing A, is bounded by

    GIANT = g(2^1433) g(3^764) C(3^120−1)^3.

We use the [earlier binary bound](../../erdos1052-divisor-cost/binary/README.md). Thus one can search with target interval [t/GIANT,t] where t = F_D or M/F_D according to the selected side. The code may also use the interval when there are no large suppliers on that side.

Enumerate according to how many large D suppliers are present.

* **Zero.** Here w = 0. Search D. If n = 6 the only large supplier is in A with valuation at least 760−30, so either side can be used. Conversely at n = 6 this is the only possibility by the bound 382.
* **One.** Then 1 ≤ w ≤ 382. If n = 5 the one remaining large A supplier has valuation at least 760−25−382 and A may be searched. Otherwise, or if D is preferred, use D. For w ≥ 120 the large D supplier is huge. For smaller w the search explicitly allows exactly one additional supplier of valuation w, larger than 500. Before the search its path gain is bounded by C(max(500,2·3^w−1)) since its successor must be even.
* **Two.** At n = 5 they account for both large suppliers. Each costs at least 760−25−382 = 353, and −2 ≤ u ≤ 0 is necessary. Either side can be used. At n = 4 there is one large A supplier. If u ≥ 120 we may use A. If w ≥ 502, both large D suppliers cost at least 502−382 = 120 and D can be used. These alternatives cover all cases since w+u = 760−dₓ−dᵧ ≥ 740. In applying the preliminary A gain test when u < 120, the large A supplier has size at least max(500,3^max(0,u)−1).
* **Three.** Only n = 4 is possible. All large suppliers are in D, so −2 ≤ u ≤ 0. Use A.

The verifier chooses whichever justified search appears cheaper based on the number of starts. It needs to rule out only one side for each assignment.

## An additional covering test

For each start p the function path encloses the possible gains by a union of closed intervals. It examines every permitted smallest-child next step q = kp−1 up to q < 50000 by the earlier rule. It recurses there and adds [1,B(q₀)] to cover stopping and all larger choices, with q₀ the first untested argument in the residue class. Multiply by g(p). The intervals for all specified starts and the Mersenne tail are multiplied independently. Rounding lower endpoints down and upper endpoints up in units of 2⁻⁶⁵ and merging intersecting intervals preserves coverage. A binary search tests whether this union intersects the interval required by the large-supplier bounds. Only an empty intersection rules out a branch.

## Checking the remaining cases

There are 3,635 distinct A queries, 1,741 D queries without an explicit extra supplier, and 292 D queries allowing a single extra supplier. For a fixed start set and extra valuation, group the intervals for all queries of the form [t/GIANT,t]. After dividing by the gain of the mandatory closure, test each current gain against the smallest upper endpoint still at least that gain. A larger endpoint requires at least as much additional gain. This gives a safe rejection for the whole group.

The search uses the same dyadic enumeration and inverse deficit comparison as the preceding proof. When a single additional supplier is permitted, the state also remembers its remaining valuation w. At each dyadic level, for every available subset of frontier children with product z, consider both 2^i z and 2^i 3^w z as possible successors. In the second case the prime must exceed 500 and spends the entire remaining allowance. Until the allowance is spent the future deficit bound includes a possible fresh charged tip. For each frontier subset take the larger of the following two bounds.

* The next vertex uses z and no charge. Use the weaker bound control(z,1,...) to allow a later charge.
* The next vertex uses 3^w z and consumes the charge. Use control(3^w z,0,...).

Here the second argument of control only distinguishes availability of a later charge. The bound also allows the search to end without spending the charge, which enlarges the possibilities.

All 1,396 grouped searches are empty by level 54. Level 1 records a conflict in the initial closure, level 2 a gain already too high. The remaining levels refer to dyadic cutoffs. A resource guard raises an error and cannot count as an empty case. This excludes exactly eight suppliers. Combined with the preceding result it proves the claim.
