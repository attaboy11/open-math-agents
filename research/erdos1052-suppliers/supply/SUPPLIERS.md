# At least six suppliers when the even ternary exponent is not divisible by eight

This is an exact integer and rational computation outside Lean for H3 of AaronChapman’s [#219757](https://github.com/lefttosolve2/open-math-agents/pull/219757). Aleksandr Rodionov’s [*Bounds on the binary and ternary exponents of unitary perfect numbers with few suppliers of three*](https://www.alphaxiv.org/abs/2611.unitary-perfect-number-exponent-bounds.pdf) gives the path bounds, the four-supplier search and the collision at 27. The proof here applies those methods with the previous large lower bounds and two different spent-root conditions. No priority claim is made.

## Results

Let a be odd and e even. Take a finite set S of primes above three satisfying

    (1+2ᵃ)(1+3ᵉ) ∏(1+p) = 2^(a+1) 3ᵉ ∏p,     p in S.

Assume a ≥ 1433 and e ≥ 764, as required by the [binary](../../erdos1052-divisor-cost/binary/README.md) and [ternary](../../erdos1052-divisor-cost/ternary/README.md) certificates for the registered range. A **supplier** is a member s of S congruent to two modulo three. If 8 does not divide e, then **S has at least six suppliers**. In case of equality, the five smallest must appear in one row below. The final supplier h is larger than 3¹²⁶−2.

| Exponent e | Five smallest suppliers | Other required primes in S |
|---|---|---|
| 2 modulo 4 | 5, 11, 17, 23 and one of 47, 53, 71, 107, 137, 191, 257 | 7, 13, 31, 43 |
| 4 modulo 8 | 5, 11, 17, 41 and one of 23, 47, 53 | 7, 19, 31, 37 |

These are necessary conditions. No surviving prefix is asserted to extend to a solution.

A separate result with no condition on e modulo eight applies if there are at most five suppliers, at most three of them below 8192. Then there are exactly three below 8192. They are (5,11,17) or (5,11,23), and S also contains 7,13,19,31. This case allows one supplier at least 8192 in addition to a supplier at least 3¹²⁶−1.

## Reserved suppliers and forced roots

Every prime above three divides the left side at most once. A prime exceeding three that divides a source 1+2ᵃ, 1+3ᵉ or a successor 1+p for p in S must be in S. Its unique such occurrence is called spent. If 27 divides a, then 87211 and 19 divide 1+2ᵃ and 21803 divides 87212. Then 79 divides 21804, so 5 divides both 20 and 80. This contradicts uniqueness. By lifting the exponent, v₃(1+2ᵃ) = 1+v₃(a) ≤ 3. The required sum of v₃(s+1) over suppliers is therefore at least e−3. For at most six suppliers this forces one supplier at least 3¹²⁶−1, which can be reserved without specifying its location.

If e is 2 modulo 4, 5 divides 1+3ᵉ and is spent by that source. If e is 4 modulo 8, 41 divides 1+3ᵉ and is spent by that source, and 7 is spent by 42. These are the spent roots and forced vertices in modes 1 and 2. In mode 0 the very large supplier still exists. Allow three arbitrary suppliers besides it and one further supplier at least 8192. This covers the stated case, including situations with fewer than five suppliers.

## The remaining case when eight divides e

Mode 3 enumerates prefixes under the assumption of at most six suppliers when eight divides e. The earlier ternary certificates exclude all even e with 3 ≤ v₂(e) ≤ 11. Therefore k = v₂(e) ≥ 12. Write x = 3^(2ᵏ)+1. Since e/2ᵏ is odd, x divides 1+3ᵉ. Also x/2 is odd and two modulo three, so some prime s₀ ≡ 2 modulo 3 divides x/2. The order of three modulo s₀ is exactly 2^(k+1), giving s₀ ≡ 1 modulo 8192. This compulsory ternary root is a supplier at least 8193.

The ternary half-exponent bound gives v₃(1+s₀) < e/2. In fact, for this root alone there is a short direct argument. Put w = v₃(1+s₀) and b = (1+3ᵉ)/s₀. Then b ≡ −1 modulo 3ʷ since w ≤ e. The integer b is even, so b ≥ 3ʷ−1. As s₀ is odd and s₀+1 is also even, s₀ ≥ 2·3ʷ−1. If 2w ≥ e, then (3ʷ−1)(2·3ʷ−1) > 3ᵉ+1, impossible for e ≥ 764. Consequently the other suppliers must together spend more than e/2−3, and e ≥ 4096 gives at least one of these at least 3¹²⁶−1. The two reserved suppliers are distinct. The mode 3 enumeration allows four other suppliers. It does not require a lower bound on the fourth ordinary supplier.

## Exact prefix enumeration

Run `python3 suppliers.py` with Python 3.9 or newer and compare against [suppliers.txt](suppliers.txt). The script uses only standard-library integers and rational arithmetic. At each cut n all primes through n have been decided. Omitted composite numbers and primes whose successor has a repeated prime factor above three cannot be in S. The free set consists of included primes not yet spent by a known successor or designated source. Inclusion requires all prime factors above three of p+1 to be free, and removes them. This enumerates every genuine prefix, allowing additional choices because some source divisors may still be undetected.

Write g(p) = (p+1)/p and B(p) = (p+1)/(p−1). A complete odd-prime product must be at least 2/(g(2¹⁴³³)g(3⁷⁶⁴)) and strictly less than two. The program tests the lower endpoint against a rigorous upper bound for every completion. A prefix reaching two is discarded.

For each remaining nonsupplier q choose one prime p above three dividing q+1 if there is one, and draw p → q. No two q use the same p. The result is a disjoint path decomposition of all remaining vertices, allowing a path to be attached to a prefix prime. Along an increasing path, after r steps from u the vertex is at least 1+2ʳ(u−1). The factors g at these lower bounds telescope, bounding the whole path by B(u). There are three types of path.

* A remaining supplier s may be followed by a nonsupplier. Its first such successor is at least 4s−1, since the multiplier in q+1 = ks must be 4 modulo 6. Thus its entire path contributes at most C(s) = g(s) B(4s−1) = 2(s+1)/(2s−1). The program reserves the large suppliers at their lower bounds. For the other remaining slots it uses the smallest still eligible supplier primes through the limit, then repeats limit+1. These factors decrease with s. Unused slots increase the upper bound.
* A path without an attached prime or supplier starts at a prime 2ʲ−1, j odd and at least three. Check j through 20 directly, counting only starts above the cut. At j ≥ 21 the sum of B(2ʲ−1)−1 is bounded by z = 8/(3(2²¹−2)), by a geometric series over odd exponents. For nonnegative xᵢ with sum at most z < 1, the product of 1+xᵢ is at most 1/(1−z).
* An unused prefix prime p can feed at most one further path. Its first remaining nonsupplier q must have q = kp−1 above the cut, with k congruent to 2 or 4 modulo 6 as p is 1 or 2 modulo 3. Test the first twenty possible multipliers in order. Discard composite q, repeated prime factors above three in q+1, or a required factor through the cut outside the free set. At the first remaining candidate use B(q), or unconditionally use B at the next untested value. Different path bounds need not be simultaneously attainable.

The search returns 32, 174, 25 and 2222 surviving prefixes for modes 0, 1, 2 and 3 respectively. In modes 1 and 2 every survivor uses all five ordinary slots through 1000 and the reserved supplier is still compulsory. This rules out all totals below six in these cases and gives the displayed classification. Mode 0 uses all three ordinary slots by 300.

Mode 3 always contains 5 and 7. Exactly 2145 of its prefixes use four ordinary slots by 1000. The remaining 77 use three slots, comprising 62 prefixes with suppliers 5,11,17 and 15 with 5,11,23. In these 77 cases a fourth ordinary supplier larger than 1000 is still allowed. The script writes `seeds1`, `seeds2` and `seeds3` in the current directory, each with one surviving prefix per line in sorted, space-separated order. SHA-256 checks guard the interfaces to follow-up calculations. These files list **all** included primes through 1000 in each prefix, with no separation by source yet.

## A further consequence for six suppliers

In both rows 9 cannot divide a, because 19 would then divide 1+2ᵃ. In the first row its successor would repeat 5. In the second row 38 already uses 19. In addition, in the first row 5 cannot divide a, because 11 would divide 1+2ᵃ and 44. The table gives **v₃(h+1) ≥ e−10** by summing the five ordinary costs, at most eight, and allowing at most two at 1+2ᵃ. Hence h is on the binary side by the ternary half-exponent bound in this project. In each row exactly one supplier divides 1+3ᵉ. Indeed a supplier dividing this source must have the order of three modulo it with 2-adic valuation 1+v₂(e). In the first row, among the ordinary suppliers only 5 and possibly 53 have this property. In the second row only 41 does. Since (1+3ᵉ)/2 is odd and 2 modulo 3, the number of its supplier factors is odd. This leaves 5 alone in the first row and 41 alone in the second. Other suppliers may still occur deeper on the ternary side.
