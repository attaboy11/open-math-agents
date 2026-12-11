# Counting divisors of the binary exponent in Erdős 1052

11 December 2026. Partial research for AaronChapman’s H3 of #219757. The estimates below use elementary proofs and exact arithmetic certificates. The price tables and the higher cost exclusions have not been checked in Lean. Neither argument bounds the number of roots in one order class or the branching below them.

The forest viewpoint follows futurum-dev (#65946), VestigeClub and adammcarter. The cyclotomic normalization follows the work of remuonageru (#97975) and its predecessors on Cunningham roots. The price argument uses the odd-exponent window and endpoint estimate in the accompanying research. There is no priority claim.

## Results and replay

Write τ(a) for the number of positive divisors of a and Ω(a) for the number of prime factors with multiplicity. In H3 let A = 1 + 2ᵃ and C = 1 + 3ᵉ.

For each (B,W) in (53,508), (359,5653), (665,11423), the following is necessary.

    τ(a) ≤ 2 · (1 + floor((e−2+W)/B)).

For example, the respective upper bounds on τ(a) are 26 when e ≤ 160 using the first pair, and 38 when e ≤ 1000 using the second. These are upper bounds over exponent ranges and do not assert feasibility. They cap the number of distinct orders of −2 modulo the binary roots, since every such order divides a. A separate asymptotic argument gives τ(a) = O_ε((log e)^(2+ε)) for each fixed ε > 0.

If a has a prime divisor at least 67 then 4Ω(a) + 2 ≤ e. For cyclotomic packets at base exponent at least 101, all but at most two must cost at least seven factors of 3.

Use standard Python 3 with assertions enabled.

    python TipPrices.py
    python PacketLevels.py

Compare with tipcheck.txt and levelcheck.txt. The programs are independent. The integer weights in the first were found by linear programming and the verification is exact using only integer and rational arithmetic. No solver is required to verify them. The second performs a finite search with an upper bound covering all unsearched larger primes. No primality oracle is assumed. Fermat tests reject composites only, with any pseudoprime conservatively retained.

## Product identity and packets

Every p in S is prime above 3. The H3 product identity is

    A C ∏(p+1) = 2^(a+1) 3^e ∏p.

Each prime above 3 on the left occurs exactly once. It is either a root dividing AC or a child dividing the successor of its unique parent. Children are smaller than parents. Thus each selection of roots and all their descendants is a finite packet. Disjoint selections give disjoint packets. No factor above 3 repeats within one successor.

Take any factor Q of A, write s = v₃(Q), and select the roots dividing Q. For this packet let K = ∑ v₂(p+1), c = ∑ v₃(p+1), and t = s+c. Cancelling all internal vertices gives

    F = ∏(1+1/p) = 2^K 3^t / Q.

Every packet has 1 ≤ F < 2 because the product over all S is 2·(2ᵃ/A)·(3ᵉ/C) < 2. In a factorization of A the total costs t, including source factors of 3, are at most e−1. Indeed C/2 is odd and congruent to 2 modulo 3, so at least one disjoint ternary root has a successor divisible by 3.

A terminal vertex or tip p has p+1 = 2^i 3^j with i≥1. Assign every vertex to a descendant tip, allowing a tip to be assigned to itself. Each group is a chain because parents are unique. Starting at p, the ith ancestor is at least 1+2^i(p−1). The comparison factors telescope, bounding the chain product by (p+1)/(p−1). Call 1−1/F the deficit. Deficits of products are at most the sums of the deficits of the factors. Hence a chain contributes at most 2/(p+1). Its contribution is also at most 1/(p+1)+1/(rp) if the first parent is at least 2rp−1. The function inc tests 2rp−1 for r=1 through 4 and falls back to r=5 if all those candidates are composite.

## Disjoint cyclotomic packets

For any b dividing a, the odd exponent identity gives

    (1+2^a)/(1+2^b) = ∏ Φ_{2n}(2^b),   n | a/b, n>1.

This follows from factoring x^(a/b)+1 at x=2^b. It does not require b and a/b to be coprime. The removed factor 1+2^b spends at least one 3, so the displayed packets share at most e−2 units of cost. There are τ(a/b)−1 of them.

Fix one such n. Set Q = Φ_{2n}(2^b), Z=Q/2^(bφ(n)), h=b·n/rad(n), x=2^(−h), σ=μ(rad(n)). Here rad(n) is the product of its distinct primes. By Möbius inversion,

    Z = ∏ (1+x^d)^μ(rad(n)/d),   d | rad(n).

All terms after d=1 have odd d≥3. Their combined product lies between 1−U and 1/(1−U), where U=x³/(1−x²). This follows from 1/(1+y)≥1−y and the elementary product lower bound ∏(1−y)≥1−∑y. Thus

    (1+x)^σ (1−U) ≤ Z ≤ (1+x)^σ /(1−U).

For b≥3, h is odd and U≤x/63. For σ=1 we have 1<Z<4/3. For σ=−1 we have 1−x<Z<1−2x/3. For the lower bound use U<x², and for the upper bound use (1+x)(1−2x/3)≥1+x/4.

Cost zero is impossible. With no factor of 3 every tip is 2^m−1 with m odd and at least 3, since it is prime above 3. Their inverse deficits sum to at most ∑ 2^(1−m)=1/3, so 2/3 ≤ 1/F ≤ 1. But 1/F is Z times an integral power of two. The stated range of Z forces that power to be one. This contradicts σ=1. For σ=−1, deficit below x forces all m>h by the individual tip factor. Thus m≥h+2 and the deficit sum is at most 2x/3, another contradiction.

## Verifying the price bound

Fix a threshold H for b and a positive integer B. For t≥B no weights are necessary. For each 1≤t<B, the function ceilings uses x₀=2^(−H) and U₀=x₀³/(1−x₀²) to bound Z in [z₀,z₁], with z₀=(1−U₀)/(1+x₀) and z₁=1/z₀. Define m=floor(log₂ 3^t). The program verifies

    1/2 < z₀ 2^m/3^t ≤ z₁ 2^m/3^t < 1.

Therefore 1/F=Z·2^m/3^t, since 1/F is in (1/2,1] and any other exponent would lie outside the interval. This gives a rational enclosure [lo,hi] of the required deficit for that t.

The certificate assigns nonnegative integer weights to an initial segment of the possible tips 2^i3^j−1 in increasing order for 1≤i≤25 and 0≤j≤17. All other tips have weight zero. For omitted tips within that rectangle we sum the individual inc bounds. Outside the rectangle the sum of 2^(1−i)3^(−j) is at most 3·2^(−25)+3^(−17), by the union bound and two geometric series. Call the combined omitted contribution T.

The verifier searches for a subset of priced tips that could supply the required deficit with total price below B−t. A tip must have j≤t and 1/(p+1)≤hi. The selected j values sum to at most t. The selected inverse factors multiply to at least 1−hi. The sum of the selected inc bounds plus T must reach lo. The search prunes only on violation of these necessary conditions or once the price is high enough. It fails loudly if any low-price selection can reach lo, even before checking more tips. Thus in an accepted certificate

    t + ∑ price(p) ≥ B

for each packet. Since a tip is used at most once, the total price is at most the sum W of the certificate. We obtain

    τ(a/b) ≤ 1 + floor((e−2+W)/B)    whenever b|a and b≥H.

For the three pairs in the opening statement, H=11. If some prime b≥11 divides a, use τ(a)≤2τ(a/b). Otherwise a has prime factors only among 3,5,7. The previous binary exclusion archive rules out 25,27,49 dividing a, so τ(a)≤3·2·2=12. For a direct check of these three exclusions, each arrow below forces the next prime by divisibility of the preceding successor.

* At 25 the binary source forces 4051 → 1013, and 1014 is divisible by 13².
* At 27 it forces 87211 → 21803 → 79 and separately 19, with 5 dividing 80 and 20.
* At 49 it forces 4363953127297, whose successor is divisible by 19².

These witnesses persist on odd multiples. TipPrices.py checks the displayed primes and divisibilities by trial division.

## Asymptotics independent of the price tables

Use the standard fixed-number consequence of Baker and Wüstholz, *Logarithmic forms and group varieties* (1993). For 1≤t≤e and either nearest bounding integer m to t log₂3, the nonzero linear form t log 3 − m log 2 has absolute value at least (e+2)^(−A) for an absolute A. It is nonzero by unique factorization. Thus the ratios 2^floor(t log₂3)/3^t stay at least a constant times (e+2)^(−A) from both 1 and 1/2. This uses the mean value theorem on a bounded interval. Taking H a sufficiently large constant times log(e+2) makes the maximum perturbation of Z small enough that the preceding normalization still holds for every t. Every packet then has deficit at least δ, for some δ bounded below by a positive constant times (e+2)^(−A).

Each packet therefore consumes total weight at least one if a tip p gets weight min(1,2/((p+1)δ)). The total over all conceivable tips is at most

    ∑_{u≥1} u min(1, 2^(1−u)/δ),

by setting u=i+j and replacing 3 by 2. Splitting at ceil(log₂(1/δ))+1 shows this is O((log(e+2))²). Hence τ(a/b) satisfies that bound for any b≥H dividing a.

If a<H, use τ(a)≤a. Otherwise multiply prime factors of a one by one until the first prefix b≥H. Its predecessor b' is below H and τ(b)≤2τ(b'). The elementary estimate τ(n)=O_ε(n^ε) follows by bounding k+1≤p^(εk) for large p and allowing a fixed constant for each remaining prime. Multiplicativity in the form τ(a)≤τ(b)τ(a/b) proves the asserted O_ε((log(e+2))^(2+ε)) bound. This last section is a mathematical argument using a published theorem. It was not formalized in Lean.

## Exhaustive gaps for costs through six

The program PacketLevels.py works with c, the cost inside the packet. An excluded interval means there is no such packet in the stated class with F in the closed interval T(1 ± 2^(−w)).

| Maximum c | T | w | Assumption on the packet |
|---|---|---|---|
| 1 | 3/2 | 45 | None |
| 2 | 9/8 | 45 | None |
| 3 | 27/16 | 64 | None |
| 3 | 81/64 | 64 | None |
| 4 | 81/64 | 100 | No 7 |
| 5 | 243/128 | 64 | No 5 |
| 5 | 243/128 | 64 | No 7 |
| 6 | 729/512 | 100 | Neither 5 nor 7 |

The assumptions are essential to the scope of this computation. Unrestricted searches at costs four through six reached our state limit without a verdict.

Start just above 3 and advance from X/2−1 to X−1, with X=2^m. A state stores the unused frontier f of the processed vertices and the accumulated powers c and K. Its partial product is exactly 2^K 3^c / ∏f. Every new prime q in the interval has all children at most X/2−1. Its successor is 2^j z with j≥1, z=3^s times a product of a subset of the frontier, s at most the unused cost. Only z≤X/2 can occur. Exactly one j puts the successor in (X/2,X], computed as the bit length of floor(X/(2z)). The choices include all compatible subsets, requiring disjoint child sets and the cost bound. Identical states may be merged since future vertices need only the frontier, the partial product and the remaining cost.

The pruning rule is an upper bound on the possible inverse deficit of the unseen part. Assign every unseen vertex to a minimal unseen descendant, producing chains as before. Such a descendant is either a tip or a first parent all of whose children are processed. Endpoints are not counted twice as children, because every child has just one parent. All numerical upper bounds use units 2^(−192), rounded upwards. The required deficit is rounded upwards too, which preserves every necessary comparison between upper bounds and required contributions.

* For unseen Mersenne tips the sum is at most 4/u by geometric summation, where u is a lower bound on the first possible power of two exceeding X. Unseen non-Mersenne tips are at most the unspent cost in number, each with odd successor part 3^s for a positive s.
* For a fixed odd successor part z, control finds the first power-of-two multiple u>X that could have q=u−1 prime. If the search stops at a chosen horizon, 2/u is an upper bound without further tests. If a candidate is found, its contribution is at least 1/u for the singleton itself, and every larger candidate with that odd part has its entire chain bounded by 1/u. The first candidate thus suffices for the upper estimate.
* For this chain, charge 1/(q+1) at the first vertex. If 2q−1 might be prime, continue from there up to three stages. A different parent is at least 4q−1 and its whole tail contributes at most 1/(2q), already covered by the next comparison term. When 2q−1 is composite, a parent is at least 4q−1. If also q≡1 modulo 3 and no cost is left, it is at least 8q−1 because 4q−1 is a multiple of 3 and 6q−1 would spend another 3. These rules bound every chain, including chains with missing stages.
* Split the upper charge for a first parent with j frontier children equally across those j children. For each child take the maximum possible share. Summing these maxima over the frontier can only overestimate the future contribution. A j-child set of product d has share at most min(2/X,1/d)/j, from the generic chain bound and q+1≥2d. Hence simultaneous pruning using the j smallest frontier primes is valid for all remaining sets of size at least j.

If the partial product exceeds the upper endpoint, discard the state. Otherwise it must be possible for the unseen deficit to reach 1 minus the partial product divided by the lower endpoint. The program rejects a state only when even the preceding upper estimate cannot reach this requirement. A run succeeds only when zero states remain. A state cap, a depth cap or interruption never constitutes an exclusion.

## Interpreting the gaps

For the cyclotomic packets at b≥101, the perturbation satisfies |1/Z−1| < 2·2^(−b). For t=1 through 6 the dyadic normalization gives centres 3/2, 9/8, 27/16, 81/64, 243/128 and 729/512 respectively. Since c≤t, the first three costs are ruled out. Cost four requires the tip 7. Cost five requires both 5 and 7. Cost six requires at least one of them. These tips cannot be shared, so all but at most two packets cost at least seven. When v₂(e)=1, the ternary source already uses 5. When v₂(e)=2, it uses 41, whose successor already supplies 7. In those cases at most one exception remains.

For the Ω estimate, start a chain of divisors of a with a prime r≥67. The first packet comes from Q=(1+2^r)/3, which is coprime to 3 by lifting the exponent. For c=0,1,2,3 the normalized product has the first four centres respectively, divided by 1+2^(−r). All four intervals rule this out. Each further multiplication of b by an odd prime u gives Q=(1+2^(bu))/(1+2^b). This is a cyclotomic packet with n=u at b≥67. Its cost t counts any factor 3 in Q as well. The zero-cost argument and first three intervals imply t≥4. The initial removed 3 and the disjoint ternary root supply two further factors. This proves 4Ω(a)+2≤e.

## A limitation on shallow pure root trees

Let q be a single binary root whose entire tree has cost zero, k its binary weight and m its smallest Mersenne leaf exponent. Put D=2^k−q>0. The pure endpoint estimate gives

    q ≥ (2/3)·2^k,    D ≤ (8/3)·2^(k−m).

Let d be the order of −2 modulo q, so d is an odd divisor of a. Write d=hk+r with 0≤r<k. Since q divides 2^d+1, it divides 2^r D^h+1. If r>0 it also divides D^(h+1)+2^(k−r), giving D^(h+1)≥2^k/6. If r=0, D^h≥q−1 gives the same conclusion. Hence

    k−3 < (h+1)(k−m+2).

For a chain with fixed t=k−m, this implies k=O_t(√d), with D bounded in terms of t. For each fixed D and d the values of k belong to a single residue class modulo the order of 2 modulo d, since q≡1 modulo d. Consequently there are O_t(1) such roots of exact order d when the order of 2 modulo d is at least √d. No comparable lower bound on that order has been assumed for general d. Long chains and growing split counts remain open.
