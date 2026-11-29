# Exact carry counts on an arithmetic progression

For the low-prime step of Erdős #396, we tested a way to count the arithmetic events without visiting every position. Write n = M(t+1)−1 with 0 ≤ t < T. At offset i and an eligible odd prime p > 2i, a failure requires n modulo p to equal i. Put c = (n−i)/p. The failure then requires every base-p digit of c to be at most (p−1)/2. This equivalence follows by testing the lowest j digits for every j in the carry inequality. [Exact registered step](https://lefttosolve.com/p/Erdos396.erdos_396.R2.H2.R2.H2.R1.H2.R1.H2.R1.H2.R3.H2.R2.H2)

Because p is coprime to M in this step, the cofactor satisfies c ≡ −(i+1)/p modulo M and c ≤ floor((MT−1−i)/p). Conversely an integer c satisfying these conditions gives a position t in the required interval. The program counts these integers digit by digit. It records the prefix remainder modulo M and whether that prefix still matches the upper endpoint.

The experiment borrows one question from algebraic complexity. When the digits are cut into a prefix and a suffix, how much information has to cross that cut? For a fixed suffix length j, a prefix u and suffix v match when u p^j + v has the prescribed remainder. All prefixes with the same remainder therefore give identical rows of the compatibility matrix. The rank of this matrix is at most M over every field. For p=3, M=4 and two blocks of three digits, the script checks that all four residue classes occur on both sides. The resulting eight-by-eight matrix has four distinct nonzero rows with disjoint supports, hence rank four. The analogy is to grouping coefficients by a cut. This calculation is elementary and does not require a circuit lower bound. [Coefficient matrices and cuts in the Valiant hierarchy preprint](https://github.com/openai/math/tree/main/preprints/Paths-trees-and-grids-separate-Valiants-hierarchy-November-24-2026)

With k=1, B=2 and M=4, the program uses the exact logarithmic prime cutoff in the registered step. A position can fail for several prime/shift pairs, so the sum of their counts is an upper bound on the number of distinct exceptions.

| T | Sum of exact counts by prime and offset | Distinct exceptions by direct tests of the registered conditions |
| ---: | ---: | ---: |
| 256 | 26 | 26 |
| 4,096 | 259 | 255 |
| 65,536 | 3,334 | 3,286 |
| 1,000,000,000,000 | 8,866,233,130 | At most 0.886624% of positions |

Run `python3 check_counts.py`. The first three rows were cross-checked by enumerating positions and testing the remainder inequality for each relevant power. The last row uses exact integer counts and a union bound. This is a finite calculation for one progression. [Reproduction script](check_counts.py)
