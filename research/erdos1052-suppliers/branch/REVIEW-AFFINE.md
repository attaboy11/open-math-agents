# Independent review of the finite packet estimates

11 December 2026 · Erdős 1052 H3 of [#219757](https://github.com/lefttosolve2/open-math-agents/pull/219757)

I checked the four Lean sources, their 12 axiom reports, the two proof descriptions and the numerical consequences below. All reports list only propext, Classical.choice and Quot.sound. I found no additional assumption or unproved declaration. The checks below concern partial results for a specified packet.

* **Affine and Half.** The descent multiplier l is even. The change D ↦ D + A(l−2) preserves positivity, and equality D = 2 at the new vertex forces l = 2 and the old D = 2. This justifies the rigidity used in the ternary cut. The binary and ternary inequalities concern their respective disjoint supports. Neither can be applied indiscriminately to the other support.
* **Antichain.** The certificate requires a nonempty set of marks and excludes all marked ancestor pairs. The correct product is D times the product of the individual weights ((q−1)/2). The extra factor of two in the Mersenne case uses the fact that a Mersenne leaf is never a root of this source. When b is the smallest marked exponent the sum on the left is odd, so the strict bound gives at most r−2. The example with exponents 3, 5, 7 requires r ≥ 17.
* **Precision.** The identity R = k₀² + K follows from M k₀ = A+B+1 and z A = M K+k₀. The positive gap u l−2K in the large-step branch is divisible by 2^(s+1), since l is even and s ≤ c. The small-step estimate legitimately increases the guaranteed power to min(s+1,c). The score inequality uses integral d and t. At m = floor(r/2), the implied upper bound on 3r+1 is 36, giving the stated contradiction for r ≥ 12 if 2m > r.

## Conditional numerical consequence

For a binary packet at r = 1433 the precision estimate allows m ≤ 686 for a power of two dividing a successor. For a Mersenne prime 2ᵐ−1 the exponent must be prime, since a proper divisor d > 1 gives a proper factor 2ᵈ−1. Testing all such exponents with Fermat's theorem to base three leaves just

    3, 5, 7, 13, 17, 19, 31, 61, 89, 107, 127, 521, 607.

Passing this test is only a necessary condition. The antichain pair inequality also excludes simultaneous 521 and 607, since 2·521+607 = 1649 > 1433. Thus the packet can have at most 12 Mersenne leaves. The two bounds apply to the same support by cancelling the initial factor of three in the binary source. This assumes neither actual feasibility at r = 1433 nor any restriction on primes outside that packet. The independent arithmetic check is outside Lean. Run `python3 -S review-arithmetic.py` to reproduce it.
