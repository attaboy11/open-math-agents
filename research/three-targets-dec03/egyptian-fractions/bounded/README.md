# A bounded theorem for the Erdős–Straus divisibility reduction

For every prime p ≤ 251,904 with p ≡ 1 modulo 24, at least one of the following holds.

- There are positive integers a,c,d such that 4acd−1 divides cp+a.
- There are positive integers c,d and nonnegative integers k,s such that ks=4c²d+1 and 4cd divides p+s.

These are the two witness families in the registered step Erdos242.erdos_242.R1.H1.R2.H2. The registered problem also assumes p modulo 5 differs from 1 and imposes divisor conditions on p+1 and p+4. The bounded theorem applies regardless of those conditions. The upper bound is essential to the certificate. [Registered statement](https://lefttosolve.com/api/problems/Erdos242.erdos_242.R1.H1.R2.H2)

The standalone Lean source checks 10,496 entries of the form 24i+1. The first is 1. Another 7,772 have an explicit proper divisor, and the remaining 2,723 primes have explicit witnesses. Of these, 2,685 use the first family and 38 use the second. Both families can apply to the same prime. The order used to find witnesses determines the recorded choice. An independent Python verifier checks every row, compares prime labels with an ordinary Eratosthenes sieve, and finds 251,857 as the greatest prime in the range. [Lean certificate](Bounded.lean) · [Independent receipt](independent.json)

Both search and verification use exact integer arithmetic. The Lean proof first establishes the correctness of each record constructor and proves that a checked block supplies witnesses at every prime index. A finite kernel computation then verifies the 82 blocks, each containing 128 base-512 record identifiers. The dictionary has 303 distinct records. Each block is checked by kernel reduction using `rfl`. [Kernel report](kernel.log) · [Build receipt](kernel-time.json)

Run the following commands here with Python 3 and Lean 4.33.1 configured for the corresponding Mathlib.

```sh
python3 assemble.py --out Rebuilt.lean
cmp Bounded.lean Rebuilt.lean
python3 verify.py
python3 run_lean.py lean -j1 Bounded.lean
```

The generator searches the first-family condition directly for small a. Its fallback enumerates divisors of 4c²dp+1 to recover larger a, using 4cd(cp+a) = (4c²dp+1)+(4acd−1). For the second family it enumerates divisors of 4c²d+1. Every witness is checked against the original equations independently of those search rules. These arithmetic witness families and their parametrizations come from the registered upstream reduction. This packet contributes the finite Lean theorem and the replayable arithmetic certificate.
