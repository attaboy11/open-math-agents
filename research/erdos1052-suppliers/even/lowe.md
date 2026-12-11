# Erdős 1052 · The even ternary exponents 2, 4 and 6

**Claim.** Let a ≥ 1, e ∈ {2,4,6}, and let S be any finite set of primes above three. The only solution of

    (1+2ᵃ)(1+3ᵉ) ∏_{p∈S}(p+1) = 2^(a+1) 3ᵉ ∏_{p∈S}p

is a = 1, e = 2, S = {5}. The binary exponent may have either parity. This is a direct arithmetic proof outside Lean. These ternary exponents lie below the range of AaronChapman's H3 of [#219757](https://github.com/lefttosolve2/open-math-agents/pull/219757).

## Estimates

Use the forest and chain comparison from the [earlier packet archive](https://github.com/attaboy11/open-math-agents/tree/ba4e29c7f5c7280639225d7496a32cd7408fa26a/research/erdos1052-divisor-cost), following futurum-dev and the authors credited there. The new ingredients here are the small-prime exclusions on the first two parent steps and the fact that an even binary exponent forces a charged root of residue 1 modulo four.

A prime above three on the left occurs exactly once and belongs to S. A vertex p dividing either source 1+2ᵃ or 1+3ᵉ is a root. Otherwise p divides 1+q for a unique parent q in S. Since 1+q is even, q ≥ 2p−1. A tip is a vertex without children, so p+1 has factors only two and three. A charged vertex is one with 3 dividing p+1. Its cost is the exponent of three in p+1.

After removing the forced ternary trees below, write T for the remaining support and F = ∏_{p∈T}(p+1)/p. All roots in T divide 1+2ᵃ. Bound F by assigning each vertex to one descendant tip, including a tip itself. Each group is a subset of the chain up from that tip. For a chain beginning at p the product is at most (p+1)/(p−1). Indeed the bound at a parent q is at most p/(p−1) by q ≥ 2p−1, so induction from the top proves the assertion. Including an ancestor in more than one upper bound only enlarges the estimate.

* Uncharged tips are Mersenne primes 2ᵐ−1 with distinct odd exponents m ≥ 3. The exponents are prime by factorization. Together those with m ≥ 5 contribute at most 12/11. The reciprocal of the product of their chain bounds is at least 1−∑_{m=5,7,…}2^(1−m) = 11/12.
* A charged tip p cannot have parent 2p−1, which is a multiple of three exceeding three. Its first parent, if any, is at least 4p−1. Its chain contributes at most ((p+1)/p)·4p/(4p−2) = 2(p+1)/(2p−1). This decreases with p. The first three possible distinct charged tips are at least 5, 11 and 23 if their costs are all one. The two smallest charged tips of unrestricted cost are at least 5 and 11.
* For even a, 1+2ᵃ is 2 modulo three, so some root in T is charged. Such a root q is 1 modulo four because −1 is a square modulo q. If this root is a cost-one tip, then 1+q = 2·3 and q = 5.

## e = 2

The ternary source is 2·5. Remove the forced tip 5, whose successor is 2·3. The remaining equation and ratio are

    (1+2ᵃ) ∏_{p∈T}(p+1) = 2^(a−1)·3 ∏_{p∈T}p,
    F = (3/2)/(1+2^(−a)).

All remaining tips are uncharged. If a is odd, the source itself spends the only factor of three. If a is even the charged root spends it, and that root cannot be a tip since 5 was already used.

If 7 occurs, its chain contributes at most 32/25. A first parent other than 13 is at least 27, giving at most (8/7)(28/26). After 13 the next potential parent 25 is composite, so the next parent is at least 51. This gives at most (8/7)(14/13)(52/50) = 32/25. Either upper bound also covers termination before the corresponding parent.

Thus F ≤ (32/25)(12/11) = 384/275 < 24/17, excluding every a ≥ 4. At a = 3 the source 9 exceeds the ternary budget. At a = 2 the source 5 collides with the ternary root. At a = 1 we have F = 1, forcing T empty. Substitution verifies the stated solution.

## e = 4

The ternary source is 2·41. Remove 41 and 7, whose successors are 2·3·7 and 8. These spend four binary factors in addition to the source's factor of two, so a ≥ 4. The remaining equation and ratio are

    (1+2ᵃ) ∏_{p∈T}(p+1) = 2^(a−4)·3³ ∏_{p∈T}p,
    F = (27/16)/(1+2^(−a)).

Here 7 is unavailable. If at most two charged tips remain, F ≤ (4/3)(8/7)(12/11) = 128/77. Otherwise exactly three charged tips each spend one unit and exhaust the cost. In particular a must be even, and the charged root must be the tip 5. Its chain consists of 5 alone. Hence

    F ≤ (6/5)(8/7)(16/15)(12/11) < 128/77.

But for a ≥ 7 the required F is at least 72/43 > 128/77. At a = 4 the forced root 17 cannot fit the zero binary budget. At a = 5 the forced root 11 has successor 12, spending two binary factors against a budget of one. At a = 6 the forced root 13 has successor 14, colliding with the already supplied prime 7.

## e = 6

The ternary source 730 = 2·5·73 forces 5 and 73. From 74 = 2·37 and 38 = 2·19 it then forces 37 and 19. Since 20 is divisible by 5, the left side supplies 5 twice. This is impossible for every a.
