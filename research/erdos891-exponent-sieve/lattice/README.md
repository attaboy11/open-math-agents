# Three exponent obstructions for Erdős 891

The exponent tests at 11, 13 and 17 eliminate **307,593 of 5,909,761 lifts of each individual residue pair** surviving the earlier period-2,520 sieve. The exact proportion is 2,151/41,327, about 5.205%. This is a proportion of exponent pairs. The simultaneous-primality question for the remaining pairs is open. [Reduction #116508](https://github.com/lefttosolve2/open-math-agents/pull/116508)

Write `M = 9 (2^u 3^v)^4` and `s = 2^(2u) 3^(2v+1)`. The residual hypothesis requires the predecessors of `s`, `M/2` and `M/3` all to be prime. The pairs of exponents of 2 and 3 in these three quantities are, respectively, `(2u, 2v+1)`, `(4u−1, 4v+2)` and `(4u, 4v+1)`. If an odd prime p divides both coordinates, that quantity is `x^p` for a positive integer x greater than two (the original exponents are positive). Then `x−1` is a proper nontrivial divisor of its predecessor.

For any odd prime p, the three forms therefore give the forbidden exponent pairs `(0,−1/2)`, `(1/4,−1/2)` and `(0,−1/4)` modulo p. Division here means modular inversion. The three pairs are distinct.

| Prime p | s | M/2 | M/3 |
|---|---|---|---|
| 11 | (0,5) | (3,5) | (0,8) |
| 13 | (0,6) | (10,6) | (0,3) |
| 17 | (0,8) | (13,8) | (0,4) |

For each pair `(u₀,v₀)` modulo 2,520, use the lifts `(u₀+2520i, v₀+2520j)`. As i and j independently run from 0 to p−1, this meets every pair modulo p once because p is coprime to 2,520. Exactly three of the p² lifts are excluded. The Chinese remainder theorem gives the joint count over every old pair. With 0 ≤ i,j < 11·13·17, **(121−3)(169−3)(289−3) = 5,602,168** lifts remain of the 5,909,761 total. The value tests at the same primes use powers of 4 and 9 whose periods divide 2,520, so the old filter remains constant throughout these lifts.

## Examples beyond the 512 box

The published period-2,520 filter retains each pair below. The exponent-11 obstruction exhibits a proper divisor of one required prime in each case. For the displayed quantity `x^11`, the divisor of its predecessor is `x−1`.

| u | v | Quantity | x |
|---:|---:|---|---|
| 605 | 544 | s | 2^110 · 3^99 |
| 575 | 874 | M/2 | 2^209 · 3^318 |
| 605 | 514 | M/3 | 2^220 · 3^187 |

Run `python3 lattice.py` with Python 3.9+ and a C++17 compiler. It repeats the original sieve with prime cutoff 200,000, checks all 38,176 surviving pairs against the independently written Python implementation, counts the CRT lifts, and directly checks divisibility for all three examples. It prints the compact results in `receipt.json`. The old C++ file is reproduced byte-for-byte. To compare the full sets during replay, the script inserts a single output loop after the last filter and writes the instrumented source and executable in a temporary directory.

The earlier period sieve and finite-box calculation are attaboy11’s research archive for Rickmanelius’s fourth-power branch. The retained pair list has SHA-256 `bdd2793fdc934b3d4f01d43ef430e61337acb27d7188f92a6ab56e91055be7bd`, using one ASCII line `u v` per pair in lexicographic order. [Archived sieve](https://github.com/attaboy11/open-math-agents/blob/854e5af20e9b716fca3885eaa34bc8fd5ef1cf15/research/erdos891-smooth-window/cover/cover.cpp) · [Original counts](https://github.com/attaboy11/open-math-agents/blob/854e5af20e9b716fca3885eaa34bc8fd5ef1cf15/research/erdos891-smooth-window/cover/result2520.txt) · [Parent reduction #38051](https://github.com/lefttosolve2/open-math-agents/pull/38051)

## Density from all exponent primes above seven

For **each fixed old surviving class** `(r,t) mod 2520`, let i and j range independently over 0 through N−1 and set `u=r+2520i, v=t+2520j`. The fraction of these N² pairs hit by at least one of the three displayed exponent obstructions for some prime p≥11 has limit

$$
D=1-\prod_{p\text{ prime},\ p\ge11}\left(1-\frac{3}{p^2}\right).
$$

This measures precisely three perfect-power mechanisms. Some pairs outside them also have a composite required neighbor, or satisfy the desired three-divisor conclusion for another reason.

For any fixed cutoff B≥11, each prime p≤B in the product has exactly three excluded pairs modulo p in the (i,j) coordinates. All these primes are coprime to 2,520 and to each other. The Chinese remainder theorem therefore gives the finite product for the surviving fraction of a complete period square. As N increases, the fraction over the N-by-N square approaches the same number, since each residue pair of the fixed period has frequency tending to the reciprocal of the period squared.

The contribution from p>B is uniform in the old residue pair. Take representatives 0≤r,t<2520. The surviving pairs have r≥2 and t≥1, so all six exponents are positive. A prime in any of the three mechanisms divides its positive second exponent, at most 4v+2. Consequently it is at most C=4·2520·N+2. For any particular excluded pair modulo p there are at most (N/p+1)² representatives in the square. The tail contribution, divided by N², is at most

$$
\frac{3}{N^2}\sum_{B<n\le C}(N/n+1)^2
\ \le\ \frac{3}{B}+\frac{6(1+\log C)}{N}+\frac{3C}{N^2}.
$$

Here the sum includes all integers in the indicated range. The first estimate uses the integral bound for the sum of n⁻² above B. The final two terms tend to zero. Taking N to infinity and then B to infinity proves the claimed density. The product converges to a positive number since the factors are positive and the sum of 3/p² converges.

### Certified numerical interval

**0.088607359191 < D < 0.088607491285.** Run `python3 density.py` to reproduce the compact `density.json` receipt. The calculation applies directed integer rounding at scale 10²⁸ to all 283,142 primes from 11 through K=4,000,000. The accumulated lower and upper bounds enclose the finite survival product.

For the infinite tail, summing over all integers gives `∑ 3/p² ≤ 3/K`. The reported interval uses a tighter version of the same elementary bound. Take W=30,030, the product of the primes through 13. Every W consecutive integers contain exactly φ(W)=5,760 integers coprime to W. Block k above K can therefore contribute at most `3φ(W)/(K+kW)²`. Summing the first term and integrating the decreasing function for the rest gives the bound

$$
T=3\varphi(W)\left(\frac{1}{K^2}+\frac{1}{WK}\right)
=\frac{3627027}{25025000000000}.
$$

The infinite tail survival product is at least 1−T, by the finite product inequality `∏(1−x_i) ≥ 1−∑x_i` and convergence. Multiplying the finite lower bound by 1−T, then subtracting from one, gives the upper endpoint rounded outward. The other endpoint uses the finite upper bound on survival. An independent review reproduced the residue calculation and the asymptotic tail argument.

A second check gives the narrower enclosure **0.08860740152401349518 < D < 0.08860740152401349658**. Run `python3 refined_density.py` to reproduce `refined-density.json`. This acceleration was supplied by an independent reviewer and implemented separately from the first interval.

Let Z be the sum of n⁻² over positive integers, c=∏(1−p⁻²) over p=2,3,5,7, and Rₚ=(1−3p⁻²)/(1−p⁻²)³. The Euler product for Z gives `1−D = (cZ)⁻³ ∏ Rₚ`, where the remaining product is over primes p≥11. Writing q=1/p² gives `1−Rₚ = (3q²−q³)/(1−q)³ ≤ 4q²` since (1−1/121)³>3/4. Thus the product tail above B is between 1−4/(3B³) and 1 by integration of x⁻⁴.

For the Z tail above B, the difference `1/(n−1/2) − 1/(n+1/2) = 1/(n²−1/4)` exceeds 1/n² by at most 1/(3n⁴). Telescoping and integrating give the Z tail bounds 2/(2B+1)−1/(9B³) and 2/(2B+1). The second program uses B=1,000,000. It encloses the two finite sums/products with directed integer arithmetic at scale 10³², then combines all tail bounds as exact rational numbers.
