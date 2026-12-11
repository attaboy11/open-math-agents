# Simultaneous cuts in a prime forest

The exact results are [Cut.antichain](Antichain.lean), Cut.marked_tips and Cut.mersenne_sum. They concern finite packets in AaronChapman’s H3 of [#219757](https://github.com/lefttosolve2/open-math-agents/pull/219757). They use the Packet formalism in DivisorCost and the prime forests of futurum-dev and others credited there. The last inequality uses the endpoint estimate quarter_tail from that file.

## Bound on any selected set of Mersenne leaves

Suppose a finite packet has source x with 3x = 1 + 2ʳ and r odd. In the moving-prime application of DivisorCost, r is a prime divisor of the binary exponent a. Mark any nonempty subset T of its Mersenne leaves. Write m(p) for the odd exponent of a marked prime p = 2ᵐ⁽ᵖ⁾ − 1 and let b be their smallest exponent. Then

    2^(b+1) ∏_{p ∈ T} (2^(m(p)−1) − 1) < 2^r,
    b + ∑_{p ∈ T} (m(p)−1) < r.

Every m(p) is at least three. Since the left side of the second inequality is odd, it is at most r−2. A singleton gives 2m ≤ r−1. Two exponents m₁ < m₂ give 2m₁ + m₂ ≤ r. Three exponents 3, 5, 7 together would require r ≥ 17. These are necessary conditions. No feasibility for any of these examples is asserted.

## General cut theorem

A finite packet with source x is a finite set S of primes above three satisfying

    x ∏_{p ∈ S} (1+p) = 2^k 3^j ∏_{p ∈ S} p.

Every such prime is a source factor or occurs once as a child of a larger prime q for which p divides q+1. Pick an antichain of vertices, meaning that none is an ancestor of another. Take any C ≥ 2 with Cx = 1+n. Suppose D divides n, and for each marked q it also divides q+1 times the product of the powers of two and three in the successors of its strict ancestors. Then

    D ∏_{marked q} (q−1)/2 < n.

The Lean declaration uses a local certificate. Give each vertex p a divisor l(p) ≥ 2 of p+1 without a prime factor in S, for instance the full part supported on 2 and 3. Let u(p) equal 1 on roots and u(child) = u(parent) l(parent) on edges. Divisors of these values are permitted provided the local divisibilities persist. The condition at q becomes D dividing u(q)(q+1). F contains all marked vertices and their ancestors. A parent of a member of F is in F and cannot be marked.

## How it works

Replace each marked q by −1. Propagate the substitution upwards through the expression p = l(p) times the remaining factors of p+1, minus one. This gives a signed integer R for the source x with D dividing x−R. The set being an antichain ensures that no substitution erases another one.

Put W equal to the product of the weights (q−1)/2 at the marked vertices. In an altered subtree with old value p and new value p′ the invariant is

    (|p′|+1) W_subtree ≤ p−1.

At the marked vertex this is equality. Products of altered factors satisfy the same bound because |uv|+1 ≤ (|u|+1)(|v|+1). Unchanged positive factors preserve it. On reconstructing a parent by multiplying by l ≥ 2 and subtracting 1, use |lu−1|+1 ≤ l(|u|+1). This proves (|R|+1)W ≤ x−1. Since D divides the nonzero integer CR−1,

    D W ≤ |CR−1| W < C(|R|+1) W ≤ C(x−1) < n.

To see the additional factor two in the Mersenne application, a Mersenne prime above three cannot divide x. Otherwise 2ʳ is −1 modulo that prime while 2ᵐ is 1. Raising both to the common exponent rm gives a contradiction since m is odd. Every marked vertex therefore has a parent. This permits D = 2^min(b+1,r), and the theorem automatically excludes b+1 ≥ r. The geometric spacing of the odd exponents gives

    ∏ (1−2^(1−m)) ≥ 1 − ∑ 2^(1−m) ≥ 2/3.

Combining the estimates gives the sum inequality.

## Scope and replay

Use Lean 4.33.1 with the same Mathlib as DivisorCost. Compile DivisorCost.lean to DivisorCost.olean, include its directory on LEAN_PATH, and run Lean on Antichain.lean. All three axiom queries in the latter returned only propext, Classical.choice and Quot.sound.

These finite inequalities do not bound the number of leaves uniformly in r. For example, for each fixed finite choice of exponents the numerical inequalities all hold for sufficiently large r. The remaining step must use more than the sizes of these selected sets.
