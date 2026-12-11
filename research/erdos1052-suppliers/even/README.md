# An even exponent of three and at most six suppliers

**Classification.** Among unitary perfect numbers in which every prime above three occurs simply, the exponent of three is even and at most six distinct primes p above three satisfy 3 ∣ p+1, the only number is **90**. Here the exponent of three can be zero, and there is no parity restriction on the exponent of two. For ternary exponents 2, 4 and 6 the same classification holds with no supplier limit.

A unitary divisor d of N is one for which d and N/d are coprime. Choosing each prime power in full or leaving it out shows that the unitary divisor sum is the product of one plus each exact prime power. The required sum is 2N. For instance 90 = 2·9·5 gives 3·10·6 = 180.

This is a proof with integer computations outside Lean. It extends the [six-supplier exclusion](../supply/TAIL.md) and uses its sources and credits, including Graham, Aleksandr Rodionov and the Left to Solve contributors. No priority claim is made. It leaves open the unrestricted question in [AaronChapman's H3](https://github.com/lefttosolve2/open-math-agents/pull/219757).

## Boundary cases

An odd N has one factor of two in 2N, so at most one prime power can occur. Neither 1 nor a prime power satisfies the equation. Thus a = v₂(N) ≥ 1. Write e = v₃(N), and S for the prime divisors above three.

If e = 0, the right side contains no three. For odd a the factor 1+2ᵃ supplies one. For even a this factor is two modulo three, so it has a prime divisor q congruent to two modulo three. It is odd, and must occur in S. Then 1+q supplies a three. Both cases are impossible.

For e positive the equation is

    (1+2ᵃ)(1+3ᵉ) ∏(1+p) = 2^(a+1) 3ᵉ ∏p,    p in S.

The [small-exponent proof](lowe.md) gives the classification at e = 2, 4 and 6. Henceforth e ≥ 8. The [ternary collision certificate](../../erdos1052-divisor-cost/ternary/README.md) uses no parity assumption on a and gives e ≥ 764 for even e. It also rules out 3 ≤ v₂(e) ≤ 11.

## Binary exponents below 111

This part works for odd e ≥ 9 as well. In [classify.py](classify.py) the small calculation starts with the closure forced by 1+2ᵃ. Whenever a prime q above three divides a known source it must occur in S, supplying another source 1+q. A repetition contradicts the equation. For a fixed pair of exponents, taking closure from both original sources gives all of S. Otherwise its largest missing member must divide the successor of a larger missing member.

Write g(t) = (1+t)/t. For a ≤ 23 split on whether 7 and 23 occur if not already forced. The sum of v₂(1+p) over S is at most a, since 1+3ᵉ is even. After debiting the selected vertices, each remaining vertex costs at least one. For an upper bound fill all remaining slots with the smallest distinct eligible primes. Exclude forced or decided primes, and primes whose successors reuse a forced prime, which is already spent. Ignoring other restrictions and replacing g(3ᵉ) by g(3⁸) only increases the bound. The largest upper bound for the complete product of gains is

    3016210176 / 1522875341 < 2.

For 24 ≤ a ≤ 110 each exponent has a repeated prime in the closure of 1+2ᵃ alone. The verifier checks [87 paths](powers.json) and 650 recursive Lucas primality witnesses. Source 0 denotes 1+2ᵃ, every other source q denotes 1+q. Repeated use of the same source requires divisibility by the square. The optional [generator](generate.py) uses SymPy. Verification uses only the Python standard library.

## Larger binary exponents

For a ≥ 111 the original proof needs two adjustments. First, v₃(1+2ᵃ) is zero for even a and at most three for odd a by the collision at 27 in the [prefix proof](../supply/SUPPLIERS.md). Thus the very large supplier and the extra reservation in mode 3 are still justified. Second, rerun the prefix bound using

    2 / (g(2¹¹¹) g(3⁷⁶⁴)).

All three generated lists agree byte for byte by direct regeneration and the recorded SHA-256 checks. They contain 174, 25 and 2,222 prefixes respectively. The [continuation proof](../supply/TAIL.md) uses only the estimate 2⁻ᵃ + 3⁻ᵉ < 2⁻¹¹⁰ on these source terms, still true here. Its exhaustive rejection of all three lists therefore applies unchanged.

Run `python3 -B classify.py` in this directory and compare with [classify.txt](classify.txt). The linked ternary and supplier results have their own replay instructions. The separate [nine-supplier result](../ninth/README.md) keeps the original H3 hypotheses, in particular odd a.
