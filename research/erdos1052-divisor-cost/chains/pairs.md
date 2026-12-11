# Limits with more than one infinite chain

Independent partial work on AaronChapman's H3 of #219757. The prime forest viewpoint follows futurum-dev, VestigeClub and adammcarter. The endpoint argument uses the same chain comparison as the adjoining work. The residue transition is proved in five_stabilizes in the accompanying Lean file. The arithmetic and computations here are separate from the Lean-checked one-chain and singleton-cut theorems. No H3 solution is asserted.

## A finite choice rule for infinite forests

Use the prime support U of a DyadicCore in the [Lean proof](../DivisorCost.lean#L4686), taking J = j−1 and s = h. The fields shift, rational, primes, closed, once and spared imply the conditions below. More generally, U can be any infinite set of primes above three with the following properties.

* Every prime factor above three in a successor q+1 belongs to U and occurs with multiplicity one in the entire collection of successors.
* The sum of the powers v₃(q+1) over U is at most J. This can be strictly less than J, since charges can escape to infinity.
* The full abundance F = ∏(1+1/q) is 3^(J+1)/2^s in (1,2), where s is uniquely determined by J.

A leaf means any prime without a child, including a leaf whose successor has factors of three. At a cut after finitely many primes in increasing order, write f for the set of frontier primes with no parent yet and b for the number of leaves still permitted. Suppose there is at least one remaining chain. Write F₀ for the abundance of the processed prefix, δ = 1−F₀/F and z for the least unprocessed prime. Then

    1/δ < z+1 < 2(|f|+b)/δ.

The strict lower inequality follows because z alone contributes deficit 1/(z+1) and the tail is infinite. For the other inequality, a tail vertex with no child in the tail is either a new leaf or attached to at least one old frontier vertex. Attachments use distinct frontier vertices. Thus at most |f|+b such minimal tail vertices occur. Assign every tail node to one such descendant. The nodes assigned to a given minimal vertex x form a subset of its unique ancestor chain, including x. At height i a node is at least 1+2^i(x−1), so the abundance contributed by that chain is at most (x+1)/(x−1), by telescoping. Equality for an infinite chain would require every parent to be exactly twice its child minus one. Such a chain from x would contain 1+2^(x−1)(x−1), a strictly larger multiple of the prime x by Fermat's theorem. Hence the inverse-abundance deficit of the chain is strictly below 2/(x+1). Summing these bounds proves the strict upper inequality. The comparison applies as well when only an upper bound on the number of tail chains is known.

At each new vertex the exact successor z+1 must be 2^t 3^a times the product of a subset of f. Here t≥1 and a does not exceed the remaining charge budget h. An empty subset uses a new leaf. For current prefix binary cost k and remaining h, set

    A = 3^(h+1) ∏_{p in f} p,    B = 2^(s+k),    E = A−B.

Cancellation in the prefix gives δ=E/A. A viable infinite completion requires E>0. For integral z the two strict bounds are exactly

    floor(A/E) ≤ z ≤ floor((2(|f|+b)A−1)/E)−1.

Intersect with z≥5 and z strictly greater than the last processed prime. That last prime is always the largest member of f. For fixed odd factor M of z+1, the first possible t is the larger of 1 and the bit length of floor(z_min/M). The search simply doubles until the upper bound fails. It discards composites using Fermat failures to bases 2, 3, 5 and 7, allowing a prime equal to a base. Pseudoprimes can only add branches. No assumption about the size, location, or number of the primes beyond the stated leaf count enters the test.

## Integer search results

For every 0≤J≤4095 the stable support must contain at least three leaves. For every 0≤J≤63 it must contain at least four. These lower bounds include charged leaves. They do not force three or four Mersenne leaves. In particular they rule out a support consisting entirely of two prime chains even if arbitrarily large powers of two occur and charges are placed far up those chains.

| Maximum total leaves tested | J values | Recursion calls | Greatest surviving prefix depth |
|---|---:|---:|---:|
| 2 | 0–4095 | 1,377,953 | 23 |
| 3 | 0–21 | 3,729,801 | 33 |

Reproduce using unoptimized Python 3 and the standard library.

    python thin.py 2 0 100 > replay-two.txt
    diff thin-two.txt replay-two.txt
    python verify_thin.py
    python thin.py 2 101 4095 > extended.txt
    diff two-extended.txt extended.txt
    python recheck.py
    python thin.py 3 0 21 > replay-three.txt
    diff thin-three.txt replay-three.txt

For two leaves, verify_thin.py checks J up to 100 using fractions. For J from 101 through 4095, recheck.py independently propagates unreduced abundance ratios and compares integers. Both enumerate subsets by bit mask and matched every row. Each row gives the permitted leaf count, J, recursion calls and maximum depth of a prefix with positive remaining deficit. The script prints “unresolved” if its state or depth guard is reached. The original Python three-leaf search hit that guard at J=22. The [C++ and GMP extension](THIN3.md) exhausted J through 63, covering 122,236,204 states. The table above reports only the Python results.

## A direct pair test after an arbitrary finite prefix

Let p and q be distinct primes above three. Starting from each prime, take a disjoint infinite prime chain xᵢ₊₁=2^tᵢ xᵢ−1 with each tᵢ positive and odd. Define X and Y as the limits of the respective xₙ divided by 2 to the sum of the preceding exponents. The infinite-chain theorem gives p−1<X<p and q−1<Y<q. The same strict lower inequality follows from the doubled-prime obstruction above.

For 3<p<q≤1,000,000, 1≤u≤128 and every integer K, the equality

    XY = 2^K/3^u

is impossible by the search in pair.py. This statement has no bound on future exponents. It applies when, following a finite prefix of the stable support, all remaining vertices lie on two such chains and the only remaining frontier primes are p and q. If the prefix spent c charges, cancellation gives u=J+1−c. If there are also unmatched finite roots whose product is W, the equation changes to XY=2^K/(3^u W). The numerical pair test makes no assertion about W>1.

Every starting prime and later prime must be 1 modulo 3, since residue 2 and an odd exponent give a composite next vertex divisible by 3. The sieve generates all such starting primes. Put A=3^u, B=2^K. At each step necessarily A(p−1)(q−1)<B<Apq. For initial p and B this gives the exact bounds

    max(p, floor(B/(Ap))) < q ≤ 1 + floor((B−1)/(A(p−1))).

For the least new prime z in either chain the previous finite choice rule gives 1/δ<z+1<4/δ with δ=1−B/(Apq). The ratio-four open interval allows at most one exponent of each parity on each side. Try the odd exponent on each side, requiring a strictly increasing sequence of added vertices and distinct chains. Extending one side by exponent t divides its remaining normalized limit by the old scaling in reverse, so the updated product numerator is B·2^t. The recursion checks the same interval again. There is no need for the first new vertex to exceed the larger of the two initial primes. As before, Fermat failures reject composites only.

    python pair.py 128 1000000

This exhausts 7,052,379 starting tuples. The greatest surviving prefix had nine transitions. See pair-million.log. Runtime in its last line depends on the machine. A depth-guard failure would raise an exception rather than certify a state.

## Why a fixed unmatched prime can matter

When all J charges of a prime packet stabilize, at least one charged prime in the stable support has no stable parent. In fact Q=(1+2^r)/3≡3 mod 4 has a root q≡3 mod 4. For r>3 prime, q has order 2r for 2 and q≥2r+1. Euler's criterion and the supplementary law for 2 give q≡3 mod 8. For large r this growing q cannot itself be charged, so it is 1 modulo 3. Thus (q+1)/4 is odd and 2 modulo 3. It has a prime divisor p≡2 modulo 3, which is charged. Pass to a fixed such p along a subsequence, possible because all charges stabilize. Its unique parent q tends to infinity, excluding every fixed parent. Consequently in the all-charges-stable case a finite unmatched denominator cannot simply be discarded. With finitely many stable leaves, at least two infinite chains in addition to this unmatched prime are needed. With infinitely many stable leaves, each sufficiently late new leaf increases the frontier by one while the fixed unmatched prime persists and the previous largest processed prime is also present. The frontier therefore has size at least three at arbitrarily late cuts.

## A sparsity theorem for rational products without prime-size cutoffs

Fix the starting pair p,q above 5 and a positive real constant C. Among the positive integers u, those permitting

    XY = 2^K/(C·3^u)

for some integer K and some disjoint infinite chains with odd exponents have natural density zero. Here p,q and C must stay fixed. This mathematical consequence does not give a pointwise exclusion for a particular u.

For each chain the state is the current prime modulo 5. Exponents congruent to 1 and 3 modulo 4 multiply by 2 and 3 respectively before subtracting one. In state 1 one may stay in 1 or pass to 2. State 2 must pass to 3. State 3 must stay in 3. State 4 can pass to 1 or 2. No later prime may be 0 modulo 5. Thus an exponent sequence consists of at most one initial step from 4, a block of exponents congruent to 1 modulo 4, at most two switching steps, and a block congruent to 3 modulo 4. A block or switch can be absent.

For a block of fixed residue the number wₙ of words of total exponent n is at most (7/5)^n, by induction on n, since the sum of (5/7)^t over t=1,5,9,… is strictly below one, and the sum over t=3,7,11,… is smaller. Choices of block totals and switching exponents up to total N add only a polynomial factor. Each normalized limit equals the starting prime minus the sum of 2 to the negative cumulative exponents. Truncation at cumulative cost N leaves an error at most 2^(−N), even when the next step jumps far beyond N. Thus the set of products for fixed starting primes has closure covered by O(poly(N)·(49/25)^N) closed intervals of length O_{p,q}(2^(−N)). Its Hausdorff dimension is at most log₂(49/25)<1. In particular it is compact and null after closure. Its logarithm modulo one remains null because the products are bounded away from zero. The irrational rotation −u log₂3−log₂C is equidistributed modulo one. Membership of this rotation in that fixed compact null set has upper density zero, proving the claim. Varying starting primes or denominators with u is outside this argument.

## An arithmetic obstruction for any rational product of finitely many chains

For two chains, merge the lists of their cumulative exponents in increasing order, keeping ties and including the initial zero from each chain. Denote this merged list by E₁,E₂,… . If XY=B/A for positive integers A,B, then for every n≥2,

    Eₙ₊₁ < Eₙ + Eₙ₋₁ + log₂(4A·max(p,q)).

In particular Eₙ = O(φⁿ), where φ is the golden ratio, and differences Eₙ₊₁−Eₙ−Eₙ₋₁ that are unbounded above suffice to prove irrationality. This applies to any positive exponents, including even ones. No supposition about the relative speeds of the chains is required.

To see this, stop at any pair of chain positions i,j with primes P,Q and cumulative exponents K,L. The combined inverse abundance of the two tails is 2^(K+L)XY/(PQ), by telescoping. Its deficit δ is at least 1/(APQ) because the numerator APQ−2^(K+L)B is a strictly positive integer. If the smaller next prime z comes from P with exponent t then 2^t P=z+1<4/δ≤4APQ by the chain endpoint comparison. Thus K+t < K+L+log₂(4Aq) since Q≤2^L q. The case coming from Q is symmetric. In either case the earlier of the two next cumulative exponents is below K+L+log₂(4A·max(p,q)). Now make the cut immediately after the first n merged entries, breaking ties arbitrarily. The most recent exponents of the two chains sum to at most Eₙ+Eₙ₋₁, giving the stated recurrence. Adding the fixed constant to every Eₙ reduces the upper bound to Fibonacci growth.

For m≥2 chains with fixed starts p₁,…,pₘ and product B/A, the identical argument gives the bound by the sum of the last m entries plus log₂(2m A·maxᵢ ∏_{j≠i} pⱼ). Thus excess unbounded above in this m-term recurrence excludes every rational product. The proof does not show that the excess is necessarily unbounded for the chains that may occur in H3.
