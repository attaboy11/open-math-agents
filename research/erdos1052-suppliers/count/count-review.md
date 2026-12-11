# Review of the distinct-prime calculation

I reviewed [count.cpp](count.cpp) with SHA-256 `046a1bd2d91d0444d4dba4c1f30814e6bd45534b35cdf8462c6c5443f7026504`. The pruning and integer ranges are sound for the four runs with size 18 and exponent selector 0, 11, 13 or 19. This is a source audit with small exact arithmetic checks. I did not repeat the full enumeration or the separate reductions to a≥356 and these four cases. Successful runs with assertions enabled and those reductions are needed for the conclusion about at least 19 primes above three.

## Invariants and the next prime

Write g(t)=(t+1)/t. Let P be the product of gains already included, G the product of omitted source gains and U the product of still missing prime gains. Then L/A=P/2 and (L/A)UG=1. In selector 0 both sources are omitted. For each fixed small exponent the entire [forced packet](../odd/ODD.md) and the ternary source are included from the start. Direct multiplication gives the following values.

| e | Number charged against size | Initial P | Initial A | Initial L |
|---|---|---|---|---|
| ≥239 | 0 | 1 | 2 | 1 |
| 11 | 6 | 8192/6561 | 2·6561 | 8192 |
| 13 | 8 | 32768/19683 | 2·19683 | 32768 |
| 19 | 10 | 8388608/4782969 | 2·4782969 | 8388608 |

The three forbidden lists agree with the forced sets. Cancelling their entire closure leaves only the binary source as a possible root source. Define δ₀=1−1/G. In every case 0<δ₀≤2⁻³⁵⁶+3⁻²³⁹<2⁻³⁵⁴.

Let D=A−L. At a visited state with l slots left, the assertion floor((l+1)A/D)<2¹¹⁰ implies δ₀<D/((l+1)A). If no prime were missing, D/A would equal δ₀, a contradiction even with spare slots. If the least missing prime is q and x=q+1, the identity gives

    1/x < D/A = 1−1/(UG) ≤ l/x + δ₀.

The strict inequality uses G>1. Thus A/D<x<(l+1)A/D. The implementation rounds the lower end strictly upwards and allows equality at the upper end. Since q exceeds the previous odd prime, the additional lower bound last+2 on x is safe.

The odd prime factors of x above three form a subset of the free vertices. Indeed each such factor is smaller than q, belongs to the support and has not already appeared on the left. All are simple. The subset product y therefore divides A. The update multiplying A by q/y and L by x/y preserves L/A=P/2 and A equal to its initial value times the product of the free vertices. The order of this list stays increasing. The loop over powers of three and positive powers of two enumerates every x=2ⁱ3ʲy in range. In particular any smaller positive binary exponent than the starting bit-length difference gives x<lo.

## Why the projection cuts work

With exactly one missing prime a true support must have A>2³⁵⁰. To see this, suppose A≤2³⁵⁰. Then δ₀<(D/A)/16 since D≥1. Hence x<2A/D≤2A by the preceding deficit argument, without requiring a new checked cutoff at this hypothetical state.

* For selector 0 the final A would be at most 2A²≤2⁷⁰¹. But it equals twice the product of the root primes, namely twice (1+2ᵃ)(1+3ᵉ) with the powers of two and three removed. The power of two removed is at most four by reduction modulo eight. The power of three is at most 3a by lifting the exponent for odd a, and one for even a. Thus final A exceeds 2ᵃ3ᵉ/(6a)>2⁷²³. For the last comparison 2ᵃ/a is increasing here and 3²³⁹>6·356·2³⁶⁷.
* For the fixed small exponents the final L is divisible by 2ᵃ. In fact its binary valuation is a+1 from the equation, since L includes the binary part of the ternary source and every successor, with only odd denominators removed. The largest remaining prime q must divide 1+2ᵃ because the entire ternary closure was removed. It cannot be 7 modulo eight, which would give 2 odd order modulo q by the quadratic character of 2. Therefore v₂(x)≤2. Just before this prime the value L already exceeds or equals 2^(a−2)>2³⁵⁰, contradicting A>L.

At l=1 the program tests the bit length of A. At 2≤l≤6 it tests that of B=A·high, a valid upper bound on A after the first possible choice. Also B≥A, which handles a support with just one prime still needed. At subsequent hypothetical states with j≤5 slots left and A′<2³⁵⁰ the estimate δ₀<(D′/A′)/16 is sufficient to give x≤(j+1)A′/D′. Hence the next denominator is bounded by (j+1)(A′)². This argument does not assume the cutoff assertion was executed in a pruned branch.

Taking the worst B=2^cut[l]−1 and applying B←(j+1)B² for j=l−1 down to 2 gives the following exact bit lengths. The intermediate bounds increase, so the estimate is valid throughout and also covers solutions with fewer than l missing primes.

| l | 2 | 3 | 4 | 5 | 6 |
|---|---|---|---|---|---|
| cut[l] | 350 | 174 | 86 | 41 | 19 |
| Final bound in bits | 350 | 350 | 350 | 343 | 340 |

Thus every cut excludes even the state immediately before the last missing prime. Testing a single size of 18 suffices to cover all smaller sizes as well.

## Implementation checks

GMP holds the exact products and divisions. Bit length in base two is exact. The positive candidate cutoff is below 2¹¹⁰. A subset product stays below half the cutoff, the last multiplication by three is below 2¹¹¹, and the initial shift of a base and final doubling of x are below 2¹¹². All fit unsigned 128-bit arithmetic. The masks and counters are in range under the asserted limits. Memoization checks equality on the entire 63-bit key and bypasses larger keys. The sieve, small divisibility tests and Fermat filters never reject a prime in their ranges. Surviving pseudoprimes add work only.
