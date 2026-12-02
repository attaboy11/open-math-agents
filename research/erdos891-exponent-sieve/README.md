# An exponent sieve for six consecutive integers around a smooth square

Consider M = 9(2ᵘ3ᵛ)⁴ with u ≥ 1 and v ≥ 0. For M ≥ 90,000, each of these conditions gives a specific integer among M−3 through M+2 with at least three distinct prime divisors.

| Common divisor condition | Guaranteed witness |
|---|---|
| gcd(2u, 2v+1) > 1 | M−1 |
| gcd(4u−1, 4v+2) > 1 | M−2 |
| gcd(4u, 4v+1) > 1 | M−3 |

If g>1 divides the two exponents of a smooth integer, that integer is a power xᵍ. Its predecessor has the proper divisor x−1. The earlier [smooth-neighbor theorem](../erdos891-smooth-window/H1Proof.lean) says a prime-power predecessor of a sufficiently large positive 2-3-smooth integer must itself be prime. Consequently this composite predecessor already has two distinct prime factors. Multiplying by its coprime companion gives the third. The three candidates use the factorizations of M−1 as (√M−1)(√M+1), of M−2 as 2(M/2−1) and of M−3 as 3(M/3−1). The source reuses the smooth-neighbor theorem underlying the existing [Erdős 891 reduction #116508](https://github.com/lefttosolve2/open-math-agents/pull/116508). [Lean proof of the proper divisor](ExponentPower.lean) · [Lean proof of the three witnesses](ExponentWindow.lean) · [Independent axiom audit and source hashes](receipt.json)

An explicit two-parameter family has u=605+27720i and v=544+27720j for all nonnegative i,j. Every pair projects to the same surviving class of the old modulus-2520 sieve. Here 11 divides both exponents of √M, and M−1 always has at least three distinct prime divisors. [Family theorem](InfiniteFamily.lean) · [Axiom report](family-verdict.log)

## How much this adds

The old sieve left 38,176 residue pairs out of 2,520². All were reproduced by two implementations. Among these, 864 entire classes are eliminated by a common exponent factor of 7. For every remaining class and every prime p≥11, the three tests each eliminate a distinct pair modulo p. The Chinese remainder theorem counts finite sets of such primes exactly. A tail estimate justifies passing to their infinite product in growing exponent squares. The three tests together cover **10.9234057147% to 10.9234057148% of the old surviving pairs**, asymptotically.

Combining the two sieves proves a **lower density above 99.4645080524%** for existence of a window witness over all exponent pairs in this branch. The denominator consists of (u,v) with 1≤u≤N and 0≤v<N as N grows. Each pair of exponents occurs once. Choosing M≥200002² makes every integer divisor from the prior finite sieve a proper divisor when required. The discarded small centers form a finite set of exponent pairs. The guaranteed lower density is

`1 − (37312/2520²) × ∏ over primes p≥11 of (1−3/p²).`

The three individual window implications and the infinite family were verified by Lean. The density calculation has a separate mathematical proof, exact integer replays and independent review. The unrestricted statement about every sufficiently large center remains open. [Density proof and original sieve credit](lattice/README.md) · [Combined calculation](lattice/combined_density.py) · [Outward-rounded bounds](lattice/combined-density.json)

## Reproduction

Using Lean 4.33.1 with the pinned Mathlib, build the exact [submitted parent](https://github.com/attaboy11/open-math-agents/commit/1f0bf229bb099569bbc2a08ab1c6076b7bac534a) and [its H1 proof](../erdos891-smooth-window/H1Proof.lean). With the resulting modules on the Lean search path, compile ExponentPower.lean, ExponentWindow.lean and InfiniteFamily.lean in that order. OddCenters.lean treats the separate u=0 case. For numerical reproduction, run the following commands from the lattice directory.

```sh
python3 lattice.py
python3 density.py
python3 refined_density.py
python3 combined_density.py
```
