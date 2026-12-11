# Small exponents and the three exceptional odd cases

Let N be a unitary perfect number in which every prime above three occurs simply. Write a and e for the exponents of two and three, and S for the primes above three. A supplier is a p in S with 3 dividing p+1. There is no restriction on the parity of a here.

**If e ≤ 10, the complete list is 6, 60, 90 and 87,360.** This statement has no supplier restriction. The same list is complete for e ≤ 238 with at most six suppliers. These are integer proofs outside Lean. The list does not address repeated prime powers above three.

* The [even-exponent argument](../even/README.md) shows a ≥ 1 and e ≥ 1. Its [direct argument](../even/lowe.md) handles e = 2, 4, 6. The [ternary certificates](../../erdos1052-divisor-cost/ternary/README.md) exclude every even e from 8 through 762 without a supplier restriction.
* The [small odd calculation](lowodd.md) gives 6, 60 and 87,360 at e = 1. It excludes e = 3, 5 and 7. The last two use a common residual target, with distinct forbidden primes. Their enumerations become empty at levels 42 and 66 respectively.
* The [odd collision proof](ODD.md) excludes 112 of the 115 odd exponents from 9 through 237, independently of the supplier count. It identifies the full forced sets at e = 11, 13 and 19. For these three, the following argument uses the six-supplier restriction. A [separate shorter estimate](FIVE-ODD.md) works for five.

## For e = 11, 13 and 19

Here a ≥ 111 by the [binary checks](../even/README.md), valid at every e ≥ 8. Let g(t) = (1+t)/t and C the completely forced ternary set. Then

    g(2ᵃ) F₀ ∏ g(p) = 2,    p in S outside C,    F₀ = g(3ᵉ) ∏_{p in C} g(p).

| e | F₀ | Remaining supplier slots | Remaining factors of three, including 1+2ᵃ | Prefixes after 1000 |
|---:|---:|---:|---:|---:|
| 11 | 8192/6561 | 4 | 8 | 106 |
| 13 | 32768/19683 | 3 | 9 | 36 |
| 19 | 8388608/4782969 | 1 | 14 | 0 |

All members of C have been spent. No other vertex can reuse any of them. The [prefix program](fixed.py) applies the [path estimates](../supply/SUPPLIERS.md) with no reserve, and a lower target of 2/g(2¹¹¹) for the gain including F₀. It rejects use of any spent vertex or negative budget. If no supplier slots remain, at most three remaining factors of three can come from the binary source. A larger remaining cost is therefore impossible. For an upper bound on future supplier paths use the smaller of the remaining slots and remaining cost. This argument uses the collision for odd multiples of 27. For even a the binary source supplies no threes.

## The continuation check

Write L/A for half the processed gain including F₀, and δ = 1−L/A. An actual prefix has δ > 0. Let f be the number of free processed primes, and s the remaining allowance of suppliers, at most one in these lists. The [continuation verifier](continue.cpp) sets K=3f+7+3s and H=1+floor(K/δ). It checks H ≤ 2¹⁰⁸ at every positive deficit, so Hδ > K.

Choose the largest child of every nonsupplier with children and draw an edge from the child to it. This gives disjoint increasing paths when restricted to the remaining vertices. An unseen path starts at a supplier, at a Mersenne prime, or at a nonsupplier whose largest child is an old free vertex. The last type uses only old free children. If the first vertex of such a path is q then its gain is at most (q+1)/(q−1), by telescoping, so its inverse deficit is at most 2/(q+1). Inverse deficits add as upper bounds.

If every remaining successor q+1 is at least H, then Hδ is at most 2f+2s+4. The four pays for Mersenne exponents spaced by at least two, contributing at most 8/3 by geometric summation, and the external binary factor contributing less than 1/8. This contradicts Hδ > K and also excludes the case of no remaining vertices. For the least successor x we therefore have

    floor(1/δ)+1 ≤ x < H.

This uses the strict positive deficit of the binary source. The next prime is larger than the current cut. Its successor is a positive power of two times a nonnegative power of three times the product of a subset of the free primes. For a nonsupplier the parity of the binary exponent is determined modulo three. Test the entire interval in decreasing order, allowing every candidate passing the necessary primality tests.

For each possible x, first bound all path starts at or above x. Use the maximum cost of a path per old largest child, allowing cost 2 on the scale H for successors at least H. Add the Mersenne terms inside the tested interval separately. Suppliers using only old children or none can use the largest supplier bound seen so far, again starting at 2. A supplier using a new child has successor at least 6(x−1) ≥ 5x, so also allow that cost for each supplier. The four for the omitted Mersenne starts and source is still included. All costs round upward on a grid of 1/4096. If their sum is at most K, the choice of x is impossible. Otherwise consume its children, add x−1 to the free set, multiply L/A by x/(x−1) and continue. The search only rejects branches on strict arithmetic grounds. A failed range assertion would stop the run.

All 142 prefixes were eliminated in 140,270 states. The maximum H−1 was 852791190656446250. The program admits unused supplier slots and does not check conflicts with the larger spent primes above 1000 in the continuation. Both relaxations can only enlarge the search.

## Replay

Run these checks with unoptimized Python 3.10 or newer, assertions enabled, and a 64-bit GCC or Clang supporting C++17, unsigned 128-bit arithmetic and GMP. The linked small and even proofs have their own replay instructions. Use a writable checkout.

    python3 -B verify_odd.py > closures.log
    diff odd.txt closures.log
    python3 -B fixed.py > prefixes.log
    diff fixed.txt prefixes.log
    g++ -O3 -std=c++17 continue.cpp -lgmpxx -lgmp -o check
    ./check 142 < powers > result.log
    diff finish.txt result.log

[Recorded verdict](finish.txt). The geometric path method follows Graham, Aleksandr Rodionov and the Left to Solve contributors credited in the adjoining proofs. For related squarefree-odd-part results see [Yi Yu](https://doi.org/10.5281/zenodo.24701207). The aim is a reproducible classification in the specified range. No priority claim is made.
