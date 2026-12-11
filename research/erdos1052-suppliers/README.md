# Erdős 1052 · Unitary perfect numbers with few suppliers of three

11 December 2026 · [H3 of AaronChapman's reduction](https://github.com/lefttosolve2/open-math-agents/pull/219757) · [Prior research](../erdos1052-divisor-cost/README.md) · [Lean results](LEAN.md)

**If all primes above three occur simply, every unitary perfect number beyond 6, 60, 90 and 87,360 must have at least 21 distinct prime divisors, at least 231 decimal digits, and at least seven distinct prime divisors p > 3 with 3 dividing p+1.** The proof places no parity restriction on the two exponents. These are necessary conditions. The existence of further numbers is open.

* [Six-supplier classification](six/README.md) with 100 completed parts and independently reviewed arithmetic bounds.
* [Distinct prime count and size](count/README.md) with a separate denominator argument and a 266,807,716-state enumeration.
* [Odd exponents and unconditional classification for e ≤ 10 within this class](odd/README.md), including [the even cases](even/README.md).

For the registered H3 at e = 764 at least **nine** suppliers are necessary. Both H3 and this case remain open. All finite classifications here use integer calculations outside Lean. The Lean results are listed separately below.

Let a ≥ 5 be odd, e ≥ 8 even and S a finite set of primes greater than three. Assume

    (1+2ᵃ)(1+3ᵉ) ∏(1+p) = 2^(a+1) 3ᵉ ∏p,    p in S.

A supplier is a member p of S for which 3 divides p+1. For example 17 supplies two factors of three because 18 is divisible by nine, but counts as one supplier. In contrast a Mersenne prime has p+1 a power of two and supplies no threes. The registered H3 asks for an upper bound depending only on e on the number of these Mersenne primes. A lower bound on suppliers by itself cannot provide that upper bound.

## How the finite proof works

The valuation at three forces at least one very large supplier if there are at most six. The ternary exponent determines a second compulsory root. Its successor cannot carry half the exponent e, which ensures that the reservations in the large-order case can be made distinct. Exhaust the support through 1000 using exact path bounds. Beyond the prefix, the shortfall of the product from two bounds the next prime both above and below. Only a few successor factorizations are possible in this interval. A verifier stops with an error if it reaches a cutoff instead of proving exclusion.

| Question | Result and verification |
|---|---|
| What can occur through 1000? | [2,421 starting configurations in three cases](supply/SUPPLIERS.md) |
| Can six or fewer suppliers suffice? | [No extension survives 57,492,022 search states](supply/TAIL.md). [Python cross-check](supply/check_review.md) and [second mode 3 implementation](supply/alternative/README.md) |
| Can seven suffice at 764? | [2,451 split tests and a separate ordered-prime replay](cost764/README.md), with [independent review](cost764/eight-review.md). This avoids factoring a 363-digit composite. |
| Can eight suffice at 764? | [No, 5,668 separate target tests](ninth/README.md) with [a second enumeration and review](ninth/nine-review.md). |
| How large can one ternary contribution be? | [At most 372 at e = 764](branch/TERNARY.md) in the ternary packet. Two further Lean checks accompany the argument. The asymptotic bound using Yu is outside Lean. |
| Which results passed Lean? | [Finite packet bounds, minimum-cost descent and the growth constraint on several infinite chains](LEAN.md). The integer enumerations above are separate from the 115 Lean axiom checks. |

The finite argument uses the earlier [binary](../erdos1052-divisor-cost/binary/README.md) and [ternary](../erdos1052-divisor-cost/ternary/README.md) exclusions. The source documents give the hypotheses, proof obligations, verification commands and credits. In particular the path comparison builds on work of Graham, Aleksandr Rodionov and the Left to Solve contributors credited in the supplier notes. No priority claim is made.
