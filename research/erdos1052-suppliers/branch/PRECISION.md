# How far below half can a binary successor go?

For AaronChapman’s H3 of [#219757](https://github.com/lefttosolve2/open-math-agents/pull/219757), using the packet formalism and sources in DivisorCost. This extends the single-vertex affine argument by retaining every multiplier on the path to a root.

## Lean result

[Precision.lean](Precision.lean) proves the following for **every vertex**, including every Mersenne leaf. Suppose a finite set S of primes above three satisfies

    (1+2^r) ∏_{p ∈ S}(1+p) = 2^k 3^j ∏_{p ∈ S} p.

If r ≥ 12, p belongs to S and 2ᵐ divides p+1, then

    2m ≤ r,        (r−2m+5)² ≥ 3r+1.

Thus m ≤ (r+5−√(3r+1))/2. For r = 1433 this gives m ≤ 686, with m ≤ 685 if p is Mersenne. That is a conditional example, not an assertion that 1433 is feasible. The gap below r/2 grows without bound. The result allows an unbounded number of smaller exponents and leaves H3 open.

The statement is UnitaryCore.Precision.successor_gap. Compile with Lean 4.33.1 and the same Mathlib as DivisorCost, after compiling DivisorCost.lean and including its output directory on LEAN_PATH. The five axiom queries returned only propext, Classical.choice and Quot.sound.

## Proof

Set x = 1 + 2ʳ. Starting at p, the parent relation is q+1 = l p with l even and at least two. Parents are strictly larger and the last prime divides x. Thus

    x + B = A p.

At the root the pair (A,B) is (a,0) with a positive. Descending a step replaces (a,b) by (a l,b+a). If d steps were taken, B < A and 2ᵈ divides A. This is Path in the Lean file.

First suppose m ≥ 3 and r = 2m+c with c ≥ 0. Set M = 2ᵐ, K = 2ᶜ and 1+p = M z. The equation becomes M(zA−MK) = A+B+1. Therefore for a positive integer k₀,

    z A = M K + k₀,       M k₀ = A+B+1 ≤ 2A.

Because A ≤ MK+k₀ and M ≥ 8, we have k₀ < 3K. Eliminate M to obtain the key small residual

    R = k₀² + K = (z k₀−K) A − K B.

In particular R ≤ 4K k₀. Also d ≤ c+1, since otherwise 2^(c+2) would divide both zA and MK and hence k₀. Put s = min(d,c), t = c−s. Then 2ˢ divides both k₀ and u = z k₀−K.

To bound how small R can be compared with A, let

    S(d,t) = ∑_{i = 0}^{d−1} max(t−i,0).

For any valid path of length d with R = uA−KB > 0 and 2ˢ dividing u, we claim

    2ˢ A ≤ R · 2^(d + S(d,t)).

At d = 0 we have B = 0, so the claim follows immediately. Otherwise write (A,B) = (a l,b+a) and strip the last edge. This replaces u by u l−K while leaving R and K unchanged. The new coefficient is positive and divisible by 2^min(s+1,c).

* If u l ≤ 2K, then l ≤ 2^(t+1). Apply the inductive estimate with d−1, max(t−1,0) and multiply through by l.
* If u l > 2K, then u l−2K is a positive multiple of 2^(s+1). Since b<a we have R ≥ 2^(s+1) a. Therefore 2ˢ A ≤ u A ≤ R+2Ka ≤ R(1+2ᵗ), which already suffices.

Finally 6S(d,t) ≤ (d+t)² + d+t. If d ≤ t, the difference is (t−2d)(t−2d+1), nonnegative for integral d and t. If d > t, sum the entire triangle. Using s = min(d,c) and d ≤ c+1 yields 6(S(d,t)+d) ≤ c²+c+6s+6. Comparing M k₀ ≤ 2A with the inductive estimate and R ≤ 4K k₀ gives

    s+m ≤ c+3+d+S(d,t),        6m ≤ c²+7c+24.

This implies 3r+1 ≤ (c+5)², also immediate when m < 3. If 2m > r and r ≥ 12, apply this inequality instead to the exponent floor(r/2). Then c is 0 or 1, so 3r+1 ≤ 36, impossible. This proves the full stated bound.
