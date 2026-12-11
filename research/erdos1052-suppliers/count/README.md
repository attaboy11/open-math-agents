# At least 21 distinct primes for any further example in the simple-prime class

**Theorem.** Let N be a unitary perfect number in which every prime above three occurs to exponent one. Either N is 6, 60, 90 or 87,360, or it has **at least 21 distinct prime divisors and at least 231 decimal digits**. This proof places no restriction on the number of suppliers. It leaves open the existence of further examples. In particular it does not apply to 146361946186458562560000, which has a factor 5⁴.

This is a proof using exact integer calculations outside Lean. The [source review](count-review.md) gives the details of the arithmetic bounds and program invariants. The [verifier](count.cpp) finished all four searches with the assertions enabled. No branch reached a resource guard. The [transcript](result.txt) contains the number of states at each remaining slot count. This does not establish the uniform Mersenne-leaf bound in [AaronChapman’s #219757](https://github.com/lefttosolve2/open-math-agents/pull/219757).

## Reductions

Write N = 2ᵃ 3ᵉ ∏p for p in S, a finite set of distinct primes greater than three. Both original prime powers are present by the [boundary argument](../even/README.md). With g(t)=(t+1)/t the required equation is

    g(2ᵃ) g(3ᵉ) ∏ g(p) = 2.

Each prime above three in 1+2ᵃ, 1+3ᵉ or any 1+p must occur in S and is used exactly once. The [small-exponent proofs](../odd/README.md) and the [odd ternary collision proof](../odd/ODD.md) imply that, after the four listed examples, only e=11,13,19 and e≥239 need checking. This uses the collision part alone at e≥9 and no supplier limit.

The [small binary checks](../even/README.md) exclude a≤23. The [new even certificate](EVEN.md) excludes every even a from 18 through 354. The earlier [odd binary collision rows](../../erdos1052-divisor-cost/binary/README.md) exclude all odd a from 25 through 1431 regardless of e. Thus a≥356, and if odd, a≥1433.

## Counting the remaining primes

Suppose S has at most 18 members. For e in {11,13,19} cancel every prime already forced by the ternary source and include its gain in the initial state. In the other case start with an empty prefix. The residual external gain G is g(2ᵃ) in the fixed cases and g(2ᵃ)g(3ᵉ) otherwise. In all cases 0 < 1−1/G < 2⁻³⁵⁴.

The search stores the processed gain divided by two as L/A. At a state with j slots left and D=A−L, any valid prefix has D positive. At every visited state the program checks floor((j+1)A/D) < 2¹¹⁰. Thus the external gain by itself cannot complete that prefix, and the least new prime q must satisfy

    A/D < q+1 < (j+1) A/D.

Indeed the inverse deficit D/A must exceed 1/(q+1) and cannot exceed j/(q+1) plus the external deficit. Every factor above three of q+1 must be an unused processed prime. Enumerate its subset product y, the positive power of two and the nonnegative power of three. For each passing choice replace A by Aq/y and L by L(q+1)/y. The old factors in y are spent and q becomes available. The search never assumes that a surviving probable prime is actually prime.

Here is the extra step that shortens the search. **Immediately before the last prime, A must exceed 2³⁵⁰.** If it did not, then q+1 < 2A, so the final denominator would be at most 2A². In the large case that denominator must include the enormous product of the two original sources after removal of twos and threes. In the three fixed cases the final numerator must carry at least a factors of two. The final prime divides 1+2ᵃ so is never seven modulo eight and contributes at most two factors of two. Both alternatives contradict A ≤ 2³⁵⁰. The [review](count-review.md) spells out the lower bounds and shows how the projection covers solutions with spare slots. In particular, a projection inside a discarded branch uses the external deficit estimate directly, independently of assertions at the states actually visited.

| e | Primes removed | States checked | Largest upper endpoint |
|---|---:|---:|---:|
| 11 | 6 | 627 | 913 |
| 13 | 8 | 2,543 | 5,746,767 |
| 19 | 10 | 57 | 257 |
| ≥239 | 0 | 266,804,489 | 171,072,973,372,053,430 |

These 266,807,716 states exclude every size through 18. Together with 2 and 3 this gives the claimed 21.

## Size in decimal digits

For the fixed ternary closures C, the remaining product contains the part of 1+2ᵃ coprime to three. This is greater than 2³⁵⁶ by the two binary exponent bounds and v₃(1+2ᵃ)≤3. Consequently N exceeds 2⁷¹² 3ᵉ ∏_{p∈C}p. For e≥239 use both sources, which between them can lose at most a factor 4·27 on removing twos and threes. Hence N > (2ᵃ3ᵉ)²/108. The numbers have at least 231, 237, 244 and 441 digits respectively in the four rows. Under the original H3 restrictions the lower bounds a≥1433, e≥764 and v₂(1+3ᵉ)=1 give at least 1,591 digits. No logarithmic rounding is used.

## Replay and sources

Use the two earlier directories and their indicated verifiers first. In this directory run the following on a 64-bit system with Python 3.10 or newer, GMP and a C++17 compiler with unsigned 128-bit integers. Do not disable assertions.

    python3 -B verify_even.py > collision.log
    diff even.txt collision.log
    python3 -B check.py > bounds.log
    diff check.txt bounds.log
    g++ -O3 -std=c++17 count.cpp -lgmpxx -lgmp -o count
    for i in 11 13 19 0; do ./count 18 "$i" || exit 1; done > count.log
    diff result.txt count.log

The [bound check](check.py) verifies the projections and the decimal thresholds. The prime forest and collision methods follow the contributors named in [the prior archive](../../erdos1052-divisor-cost/README.md) and the [odd-case notes](../odd/ODD.md). The ordered next-prime test adapts the inverse-deficit argument in the [supplier search](../supply/TAIL.md). This is a reproducible result for the stated class with no claim of priority.
