# Optional consequence with at most five suppliers

Use the [odd-exponent classification](ODD.md) first. Under the additional assumptions a ≥ 9 and at most five suppliers, **there is no solution for odd e from 9 through 237**. This is an arithmetic argument with exact rational checks outside Lean. Run `python3 five_odd.py` and compare against [five_odd.txt](five_odd.txt).

Write g(p)=(p+1)/p, B(p)=(p+1)/(p−1), and C(p)=2(p+1)/(2p−1). Remove the full forced set from S. No other successor can use any of those primes. Each remaining nonsupplier having a prime above three dividing its successor chooses one such prime as its predecessor. No predecessor is used twice and each step strictly increases, so this partitions the remaining vertices into paths beginning at suppliers or at Mersenne primes. Along a path from p the vertex at step r is at least 1+2ʳ(p−1), yielding the telescoping bound B(p) for the product of g along the whole path. The first step from a supplier p has the form tp−1 with t ≡ 4 modulo 6, so g(p)B(4p−1)=C(p) suffices. Subsequent steps use t ≡ 2 modulo 6.

Following Aleksandr Rodionov’s [*Bounds on the binary and ternary exponents of unitary perfect numbers with few suppliers of three*](https://www.alphaxiv.org/abs/2611.unitary-perfect-number-exponent-bounds.pdf), sharpen C(5) and C(11) using the shortest steps through 19,37,73 and through 43 respectively. The next candidates 145 and 85 are composite. This gives H₅=128/97 and H₁₁=64/57. For pure paths, 7 is spent, 31 may advance to 61 but 121 is composite, and 253 is composite after 127. All skipped shortest steps are covered by the inequalities B((t+6)p−1) ≤ g(tp−1) checked in the [script](five_odd.py). The Mersenne starts at odd exponents at least 13 have total sum of B(p)−1 at most z=8/(3(2¹³−2)) by geometric summation. Their product is at most 1/(1−z). Hence the pure paths contribute at most

    P = g(31)g(61)B(487)g(127)B(1015)/(1−z).

Let Fₑ be g(2⁹)g(3ᵉ)P multiplied by g on the forced set. To attain two, the remaining supplier paths must bring this upper bound to at least two. The script verifies the following bounds are all strictly below two.

* For e=19 the bound is F₁₉ alone.
* For e=11 there are at most three remaining suppliers. If 5 is absent use F₁₁ C(11)C(23)C(29). If 5 is present but 11 is absent use F₁₁ H₅ C(23)C(29). Here 17 is already spent.
* For e=13 the only two remaining slots, in the absence of 11, give F₁₃ C(23)C(29) since 5 and 17 are already spent.

Write v=v₃(1+2ᵃ). If a is even, v=0. Otherwise v=1+v₃(a) by lifting the exponent. An odd multiple of 27 for a would force both 19 and 87211 from the binary source, then 21803 from 87212 and 79 from 21804, using 5 twice. Thus v≤3.

* For e=11 with both 5 and 11, the forced successors supply three units of valuation at 3. The two named primes supply one each. The final supplier must supply 6−v. If v=3 then 19 divides 1+2ᵃ so it cannot serve as a predecessor of any later vertex. This truncates that path at 19. The last supplier is at least 2·3³−1, giving F₁₁ g(5)g(19)H₁₁ C(53). Otherwise the last supplier is at least 2·3⁴−1, giving F₁₁ H₅ H₁₁ C(161).
* For e=13 with 11, the forced successors supply four units and 11 supplies one. The last supplier must supply 8−v ≥ 5, giving F₁₃ H₁₁ C(485).
