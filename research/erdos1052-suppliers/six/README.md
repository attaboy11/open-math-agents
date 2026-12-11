# The six-supplier classification without a parity assumption

**Theorem.** Suppose N is unitary perfect and no prime greater than three divides N twice. If at most six distinct primes p > 3 dividing N have 3 ∣ p+1, then **N is one of 6, 60, 90 or 87,360**. All four qualify. There is no restriction on the exponents of two and three.

This proof uses exact integer computation outside Lean. It concerns a restricted class of the [Erdős 1052 problem](https://www.erdosproblems.com/1052). The uniform bound on Mersenne leaves in [H3 of #219757](https://github.com/lefttosolve2/open-math-agents/pull/219757) remains open. A supplier means a **distinct prime**, regardless of the number of threes in its successor.

## Reduction

Write a and e for the exponents of two and three, S for all prime divisors above three, and g(t)=(1+t)/t. The [small-exponent proof](../odd/README.md) gives the list for e ≤ 238 under the six-supplier assumption. It includes the parity and zero-exponent boundary checks from the [even case](../even/README.md). The four examples have factorizations 2·3, 2²·3·5, 2·3²·5, and 2⁶·3·5·7·13. Multiplying one plus each exact prime power gives twice the number in each case.

For e ≥ 239, the earlier binary checks imply a ≥ 111 without a parity restriction. The required equation is

    g(2ᵃ) g(3ᵉ) ∏_{p in S} g(p) = 2.

We prove a contradiction. Unlike the earlier three-mode search this computation requires no reserved root of a specific order and no parity of e. It uses the same [prime paths and prefix estimates](../supply/SUPPLIERS.md), with the changes below.

## Find the large supplier twice

The source 1+2ᵃ supplies at most three powers of three. For even a it supplies none. For odd a use lifting the exponent and the collision at 27 described in the prefix proof. Thus at least 236 factors of three must come from the suppliers. Pick a supplier p of maximum valuation. Among at most six suppliers it contributes at least 40 factors of three. Reserve its path using p ≥ 3⁴⁰−1, with at most five ordinary suppliers.

Run [six.py](six.py) with lower target 2/(g(2¹¹¹)g(3²³⁹)), cut 1000 and no fixed spent vertex. Requiring all primes above three in each processed successor to be free when it is added enforces the prime forest. The prefix calculation gives [37,147 lists](six.txt). Of these, 102 have three suppliers, 2,898 have four and 34,147 have five.

Now **three** suppliers at most 1000 can contribute at most 18 factors of three between them. The remaining at most three suppliers have to contribute at least 218. Thus our reserved p has p+1 ≥ 3⁷³. This sharper estimate is used only after the prefix enumeration. At most two ordinary supplier slots are left in a tail.

## Exhaust the tails

The [review](six-review.md) checks the budget for unseen terms, largest-child paths, the descending scan, limits and integer widths. Its addendum deals specifically with [fast.cpp](fast.cpp), the version used for the result. The earlier [close.cpp](close.cpp) gives the simpler path bound and is included for comparison. The run totals here refer solely to fast.cpp.

Let L/A be the processed gain divided by two, δ = 1−L/A, f the number of unused processed primes, and s the remaining ordinary supplier slots. At a true prefix δ>0. Put K=3f+7+3s and H=1+floor(K/δ). The program asserts H≤2¹⁰⁸ at every positive-deficit step. Thus Hδ>K. The total scaled deficit from the two external gains and the reserved path is less than 1/4 by the bound on p. Mersenne paths starting with successor at least H cost at most 8/3 on the same scale. Their combined allowance is four. Other paths whose first successor is at least H cost at most two each.

To cover all remaining vertices draw an edge to each nonsupplier from its **largest** child if there is one. An unseen path can then start at a Mersenne prime, at a supplier, or at a vertex whose children are all free processed primes. There is at most one path per such largest child. Consequently there must be a least new prime z with

    1/δ < z+1 < H.

The lower bound uses the positive deficit of the external factors. The upper bound follows because 2f+4+2s < K. The program enumerates every possible x=z+1 in that interval above the current cut as a product of a positive power of two, a nonnegative power of three and a subset of the free primes. A failed primality test discards a composite. A surviving pseudoprime can only add choices.

For a path starting at q with u=q+1 the general inverse deficit bound is 2/u. The continuation bound follows by telescoping, multiplying the later deficit by q/u. The following refinements are used.

| Condition | Upper bound for that path |
|---|---:|
| q supplies three, so any following nonsupplier has multiplier at least four | 3/(2u) |
| q is a nonsupplier and 2q−1 is composite, so the next multiplier is at least eight | 5/(4u) |
| q is a nonsupplier and the second doubling 4q−3 is composite | 13/(8u) |

Process candidates from largest to smallest. Thus for a proposed next x, larger successors up to H−1 have already been tested. Keep the best upper cost for each old largest child and a maximum per ordinary supplier. Sum the Mersenne bounds separately. For an ordinary supplier using a future child the successor is at least 6(x−1) ≥ 5x, so allow that possibility as well. Debit all old children consumed by x, then include the path from x−1 once. All upper costs round up on a grid of 1/4096. A scaled sum at most K is impossible. Otherwise update the gain by x/(x−1) and recurse. A range or resource failure aborts the run. It never counts as a rejection.

## Reproduction and result

Run with Python 3.10 or later and a 64-bit GCC or Clang supporting C++17, unsigned 128-bit arithmetic and GMP. Assertions are required. The argument 4 chooses the number of parallel processes and can be reduced to 1. The script verifies the generated seed file by SHA-256. Each line with zero-based index i goes to part i modulo 100.

    python3 -B six.py > prefix.log
    diff six.txt prefix.log
    g++ -O3 -std=c++17 fast.cpp -lgmpxx -lgmp -o quick
    python3 -B recheck.py 4 > replay.log
    diff results.txt replay.log

All 100 parts finished. The [complete table](results.txt) records **1,815,100,943 states** and 4,535,149,296 rejected choices from the path test. The largest upper endpoint was 121872221959505400888327306092, below 2⁹⁷. No extension survived. The tests column counts calls to the primality screen on cache misses and uncached inputs, including doubling checks. It does not count distinct primes.

## Sources and scope

The search uses the path comparison credited to Graham, [Aleksandr Rodionov’s supplier method](https://www.alphaxiv.org/abs/2611.unitary-perfect-number-exponent-bounds.pdf), and the Left to Solve prime forest and collision work credited in the [preceding certificates](../supply/SUPPLIERS.md). The new computation uses a second estimate for the same reserved prime after enumerating the small suppliers, followed by the ordered deficit test. The source review did not repeat the full billion-state run. No priority or upstream acceptance is claimed.
