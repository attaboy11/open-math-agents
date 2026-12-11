# Seven distinct suppliers are necessary

**Theorem.** Let a be odd, a ≥ 5, e even, e ≥ 8, and S a finite set of primes larger than three satisfying

    (1+2ᵃ)(1+3ᵉ) ∏(1+p) = 2^(a+1) 3ᵉ ∏p,     p in S.

Then **at least seven distinct p in S have 3 dividing p+1**. A power of 3 in one successor counts just once. This is an integer computation with a proof of the enumeration below. It applies to the registered H3 and does not require a factorization of either source at the actual exponents. The result is outside Lean.

The preceding [prefix calculation](SUPPLIERS.md) gives the initial states. It uses our earlier [binary](../../erdos1052-divisor-cost/binary/README.md) and [ternary](../../erdos1052-divisor-cost/ternary/README.md) certificates. In particular a ≥ 1433 and e ≥ 764. The argument extends the path comparison used by Graham and the finite supplier bounds of [Aleksandr Rodionov](https://www.alphaxiv.org/abs/2611.unitary-perfect-number-exponent-bounds.pdf). The low-cost prefix method is credited there to the Left to Solve participants, including Rexarrior. No priority claim is made.

## Reduction to three lists

Suppose there are at most six suppliers. Put k = v₂(e). A supplier is reserved above 2¹¹⁰ in every case. Modes 1 and 2 have no remaining supplier through that cutoff. In mode 3 there can still be a compulsory ternary root and at most one ordinary supplier. Here are the inputs from the prefix proof, which also verifies distinctness of the two reservations in mode 3.

| Mode | k | Compulsory spent root | Ordinary supplier allowance | Prefixes at 1000 |
|---|---|---|---:|---:|
| 1 | 1 | 5 | 5 | 174 |
| 2 | 2 | 41 | 5 | 25 |
| 3 | at least 12 | q₀ dividing 3^(2ᵏ)+1 and congruent to 2 modulo 3 | 4 | 2,222 |

The cases 3 ≤ k ≤ 11 are already excluded. In mode 3 the order of 3 modulo q₀ is 2^(k+1). Consequently q₀ ≡ 1 modulo 8192. Any other, unidentified source prime may provisionally be treated as free. This only enlarges the set of continuations.

## The interval for the next prime

Process the primes in increasing order. A prime is free if it has appeared but has not been spent by a processed successor or a designated source. A prime above three cannot appear twice on the left of the original equation since it occurs at most once on the right. Every prime divisor above three of the next successor must therefore be a different member of the current free set f.

Let P be the abundance of the processed primes, the product of (1+p)/p. Set δ = 1−P/2. A genuine prefix has δ>0 since the two original sources have positive gains. Let b be the unused ordinary supplier allowance, either zero or one. Define K = 2·card(f)+8+2b and H = 2¹¹⁰.

A supplier larger than H still remains at every processed prefix. Let z be the smallest remaining prime. Then

    1/(z+1) < δ ≤ (K−4/3)/(z+1) + 2⁻ᵃ + 3⁻ᵉ.

Indeed δ is the deficit of the product of all remaining gains including the source gains, where the deficit of G ≥ 1 is 1−1/G. The lower bound is strict because the source gains exceed one. Deficits add as upper bounds. Use the [prefix proof's path assignment](SUPPLIERS.md) only on the remaining vertices. A path starting at u has gain at most (u+1)/(u−1), hence deficit at most 2/(u+1). At most card(f) paths start attached to a free prime, and at most 2+b paths start at remaining suppliers, counting the large supplier above H. The rest start at distinct Mersenne primes, with u+1 = 2ʲ at distinct odd exponents. Summing from the first such exponent by a geometric series gives at most 8/(3(z+1)). This proves the upper estimate.

At each state with δ>0 the program verifies floor(K/δ) < H. This implies δ/K > 1/H > 2⁻ᵃ+3⁻ᵉ, and therefore z+1 < K/δ. In particular the cutoff never discards a possible solution. With n the last processed integer, including the initial cutoff of 1000, the inclusive search interval for x = z+1 is

    max(n+2, floor(1/δ)+1) ≤ x ≤ floor(K/δ).

## Exhausting that interval

The state represents P/2 = L/A exactly. Start with A twice the product of the prefix primes and L the product of their successors, cancelling spent child factors. Given a subset of f with product y, the possible x are as follows.

1. For a nonsupplier, x = 2ᵗy. The parity of t ≥ 1 is forced by x ≡ 2 modulo three.
2. For an ordinary supplier with b = 1, x = 2ᵗ3ᵛy for positive t,v. This consumes the last ordinary allowance.
3. For a compulsory root in mode 3, x = 2·3ᵛy and 3ᵛy ≡ 1 modulo 4096. Here 1 ≤ v ≤ 69 since x < H. A finite table checks uniqueness of v in the range 1 through 70 for each odd y modulo 4096. Repeated squaring checks for some k ≥ 12 such that 2^(k+1) divides z−1 and 3^(2ᵏ) ≡ −1 modulo z. Its source occurrence spends z immediately.

Trial factors and Fermat tests in bases 2, 3, 5 and 7 reject only composites. All tested numbers are above 1000. Composite survivors add branches. Remove the chosen subset and add z to the free set unless it is the reserved root. Update A to (A/y)z and L to L(x/y). Hence the new P is the old P times x/z. The search can only terminate a branch at a nonpositive deficit or when there is no eligible successor in the entire interval.

GMP handles A, L, both endpoints and modular powers. Unsigned 128-bit arithmetic is used only after checking the upper endpoint below 2¹¹⁰. A subset product is multiplied only when the result is at most half the upper endpoint. The initial shift from the difference of bit lengths can overshoot by at most two bits after parity adjustment. Each subsequent loop multiplies a candidate by at most four before checking the endpoint. The table uses only the low 12 bits of a 64-bit unsigned product. All subset masks have fewer than 63 positions. The resource and range checks abort the run on failure. They do not count as exclusions.

## Replay and outcome

Run from this directory with Python 3.10 or newer and a 64-bit C++17 compiler supporting unsigned 128-bit integers and GMP. Keep assertions enabled.

    python3 -B suppliers.py > prefixes.log
    diff suppliers.txt prefixes.log
    g++ -std=c++17 -O3 tail.cpp -lgmpxx -lgmp -o tail
    for i in 1 2 3; do ./tail "$i" < "seeds$i" || exit 1; done > results.log
    diff tail.txt results.log

[Verifier](tail.cpp) · [Recorded output](tail.txt)

| Mode | States visited | Primality screens | Largest upper endpoint |
|---|---:|---:|---:|
| 1 | 2,445,375 | 20,044,968 | 8,991,987,825,266,163,504 |
| 2 | 78,505 | 583,067 | 39,918,466,054,555,255 |
| 3 | 54,968,142 | 438,827,545 | 7,010,310,045,628,747,529,214 |

All 57,492,022 states close without hitting a cutoff. No mode 3 special-root candidate survived the necessary tests. This proves the theorem. The first two modes also have [an independent Python replay](check_review.md). The larger run has a [separate arbitrary-precision implementation and sample checks](alternative/README.md).

At least seven suppliers is a necessary condition only. The uniform Mersenne-leaf bound in H3 is still open.
