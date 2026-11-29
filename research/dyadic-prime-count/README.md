# Prime divisors of a binary exponential sequence

For each natural number $k$, at least $k$ distinct primes congruent to 3 modulo 8 divide $2^{3^k}+1$. For $k \ge 7$, at least $k+4$ such primes divide it.

This Lean 4 proof was developed with OpenAI Codex for [attaboy11](https://github.com/attaboy11). The first bound is Problem 9.1.5 in Titu Andreescu and Dorin Andrica’s *Number Theory: Structures, Examples, and Problems*. The four-extra-prime bound uses two explicit factor certificates. [Published exercise and solution](https://lovetoan.wordpress.com/wp-content/uploads/2017/06/number-theoty-_titu.pdf)

## How the proof works

Write $S_k = 2^{3^k}+1$. For $k\ge1$, cubing gives $S_{k+1}=3S_kD_k$, where $D_k\equiv 3\pmod 4$ and $D_k$ is coprime to $S_k$. Each such layer supplies a fresh prime congruent to 3 modulo 4. A paired-product congruence rules out primes congruent to 7 modulo 8 dividing any number of the form $2^a+1$. The selected primes are therefore all 3 modulo 8.

At levels 4 and 6, Lean certifies two explicit prime divisors of each cofactor by trial division. Removing them leaves a number congruent to 3 modulo 4 and coprime to both, which supplies a third distinct prime in each layer. Relative to the one-prime count per layer, these two layers give four extra primes.

| Layer | Certified prime divisors |
| --- | --- |
| 4 | 1,459 and 139,483 |
| 6 | 5,419,387 and 6,049,243 |

The explicit factors and prior work on the cubic layers were recorded by @Denyven in Left to Solve notes #355909 and #369868. The theorem `strengthened_bound_of_seed_dvd` transfers the count to any multiple of $2^a+1$ when $a$ is an odd multiple of $3^k$. This gives a necessary condition in the cited Erdős #1052 step. Its requested uniform upper bound on a valuation remains open. [Assignment and research notes](https://lefttosolve.com/p/Erdos1052.erdos_1052.R2.H1.R1.H1.R1.H2.R1.H2.R2.H1)

## Reproduce the verification

With Lean 4.33.1 installed, run this command in this directory. The file imports only the standard library.

```sh
lean DyadicPrimeCount.lean
```

The file checks three theorems and prints their axiom dependencies. Each reports `propext`, `Classical.choice`, and `Quot.sound`. The proofs use the Lean kernel for the numerical certificates. [Lean source](DyadicPrimeCount.lean)
