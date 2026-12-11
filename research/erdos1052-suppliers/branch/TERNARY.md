# A congruence test for the ternary packet

The first two sections are proved in [ModularTernary.lean](ModularTernary.lean), importing [Precision.lean](Precision.lean). The last section combines the Lean result with an external theorem of Kunrui Yu. It is a separate mathematical deduction outside Lean. This concerns the third step of AaronChapman’s [#219757](https://github.com/lefttosolve2/open-math-agents/pull/219757), using the finite packet formalism from DivisorCost.

## A path gives an unusually close 2-adic approximation

Let C = 1+3ᵉ. Assume the finite set S of primes above three satisfies

    C ∏_{p ∈ S}(1+p) = 2^a 3^j ∏_{p ∈ S} p.

Take p in S with 3ᵐ dividing p+1, where e=2m+c, c≥0 and m≥2. Put M=3ᵐ, K=3ᶜ and p+1=Mz. Choose any divisor W of C below p, possibly 1. UnitaryCore.Precision.ternary_distance produces positive integers u,n such that

    0 < u < 3K,        K < zu,        z is even,
    W·2^n divides MK+u,        W·2^(n−1)·z divides MK+u,
    M ≤ 8K(4K)^(n−1),         m ≤ (c+2)n.

If m ≥ c+2, then zu ≤ 2K as well.

Split C into W and C/W and split the packet accordingly. Every vertex assigned to W is at most W, so p lies in the other packet. Trace p through its d ancestors to the root there and multiply the coefficients by W. This gives C+B=Ap with B<A and W·2ᵈ dividing A. Set n=d+1. Each edge has even multiplier l≥2 and changes the coefficients (a,b) to (l a,a+b) when descending the tree.

As in the binary argument, writing zA=MK+u gives Mu=A+B+1≤2A and 0<u<3K. Indeed A≤MK+u and M≥9. The residual satisfies

    R = u²+K = (zu−K) A − K B > 0.

This forces zu>K. Also Mzu≤2MK+2u, so if m≥c+2 then 2u<M, forcing zu≤2K. The congruences follow from the equation for zA and the evenness of z.

For any positive coefficient v with R=vA−KB>0 we have A≤R(4K)ᵈ. At a root this follows from B=0. Otherwise remove the edge l, replacing v by the positive coefficient lv−K. If l≤4K the inductive bound suffices. If l>4K then R=vl a−K(a+b)>la/2, which already suffices. Finally R≤4Ku. Combining Mu≤2A with the path estimate yields the last two bounds.

## An exact application at e=764

UnitaryCore.Precision.ternary_764 proves that **every vertex of the ternary packet has v₃(p+1) ≤ 372**. This is also true of the subpacket for C/82 after separating the 41 root and its child 7. It does not apply to primes allocated to the binary packet.

Suppose 3³⁷³ divides p+1. Use m=373 and c=18 regardless of whether any higher power also divides p+1. Take W=82, which divides 1+3⁷⁶⁴ and is smaller than p. Since

    3^373 > 8·3^18 (4·3^18)^18,

we have n≥20. Thus u is congruent to −3³⁹¹ modulo 82·2²⁰. The least positive representative is 58,670,453. But zu ≤ 2·3¹⁸ = 774,840,978, so z≤13 and z is even. In order for z=2,4,6,8,10,12 the integer 3³⁷³z−1 has a proper divisor 5,1031,47,53,359,5 respectively. No possibility is prime.

With Lean 4.33.1 and the Mathlib used for DivisorCost, first compile DivisorCost.lean and Precision.lean, including the output folders in LEAN_PATH. Then run Lean on ModularTernary.lean. The two axiom requests returned only propext, Classical.choice and Quot.sound. The numerical checks use elementary division and kernel reduction.

## A growing gap for arbitrary large e, outside Lean

The congruence result implies that for some absolute constant γ>0, whenever e is sufficiently large, every vertex of the ternary packet satisfies

    2 v₃(p+1) ≤ e − γ √(e / log e).

To see this, take W=1. For 2≤m≤e/2 write c=e−2m. The positive integer u from the first section is odd and below 3^(c+1). We have

    m/(c+2) ≤ n ≤ v₂(3^(m+c)+u) ≪ (c+1) log(e+2).

The last inequality uses K. Yu, [p-adic logarithmic forms and group varieties II](https://doi.org/10.4064/aa-89-4-337-378), Acta Arithmetica 89 (1999), 337–378, Theorem 1, pp. 337–339. Use Yu’s field ℚ(ζ₃) to satisfy (1.2) at the prime 2, which is inert. The valuation there agrees with the ordinary 2-adic valuation on rational numbers. The two bases are 3 and −u, both units there, with integer exponents m+c and −1. The product minus one is −(3^(m+c)+u)/u, which is nonzero. The heights in (1.5) are O(1) and O(c+1). In (1.8) take e+2. Yu’s constant in (1.10) depends on the number of bases, the field degree and the prime data, all fixed here. The number of bases and the degree are both two, the rational prime is 2, the ramification index is 1 and the residue degree is 2. No independence assumption is required for the first conclusion of Theorem 1. Condition (1.11) only permits a sharper constant, which is unnecessary.

For u=1 or more generally u=3ᵗ with t≥0, there is also a direct check. Remove the odd factor 3^min(m+c,t) from 3^(m+c)+3^t. The rest is 1+3^|m+c−t|, congruent to 2 or 4 modulo 8, so its valuation is 1 or 2. For other perfect powers u, the first conclusion applies without any change.

This proves m ≪ (c+2)² log(e+2). For sufficiently large e a valuation of at least floor(e/2) would contradict this bound with m=floor(e/2) and c≤1. Therefore we can take m equal to the valuation if it is at least two. When m≥e/4 the claimed gap follows by rearranging the bound. Smaller m satisfy it trivially. No explicit size threshold is claimed for this deduction. It gives no uniform bound on the number of Mersenne leaves.
