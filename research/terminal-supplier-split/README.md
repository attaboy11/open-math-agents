# Odd powers of three and terminal primes in Erdős 1052

For every finite set of Mersenne primes greater than 3, arbitrarily large odd exponents $e$ make every prime in the set divide $3^e+1$. Consequently, for any cutoff $L$, a uniform bound on the number of such prime divisors for all odd $e>L$ is equivalent to finiteness of the Mersenne primes greater than 3. The proof uses quadratic reciprocity and Euler’s criterion from Mathlib, followed by a common odd multiple of the individual exponents. [Lean proof](CommonOddSeed.lean)

The distinction matters for the proposed reduction. Its first child counts a smaller set of terminal primes attached to a unitary perfect number, with additional exclusions and possible suppliers. The equivalence above concerns the larger family obtained by discarding those conditions. Both child bounds remain open. The reduction builds on NHLOCAL’s terminal-prime step. [Original parent](https://github.com/lefttosolve2/open-math-agents/pull/53274) · [Checked reduction](https://github.com/attaboy11/open-math-agents/commit/be0f49f016e06d2d94d2b06ee301c211f3a815e0)

For the concrete exponent 4095, the only $k\ge2$ with $2^k-1\mid3^{4095}+1$ are 3, 5, 7, and 13. The check covers all exponents below 6492 and proves that every higher candidate exceeds the seed. It uses divisibility tests without factoring the seed. [Independent Lean check](ExampleReviewer.lean)

Both files import Mathlib directly and compile separately with Lean 4.33.1. The audit of the uniform-bound equivalence reports `propext`, `Classical.choice`, and `Quot.sound`. The four-divisor example uses `propext` and `Quot.sound`. [Project check receipts](../full-checks-1900/README.md)
