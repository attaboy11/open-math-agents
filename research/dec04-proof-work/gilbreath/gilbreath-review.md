# Independent check of the finite Gilbreath row

The registered H1 asks that positions 1 through 8,095 inclusive of row 97 be at most 2. The staged reduction has Git blob 89d999ea1f7d4d58e4d32e317928c61c5f802d8f, identical to the canonical main branch at commit 9bf2c8ac560a37dff82080bfd5c40fc6314fe1f8. [Registered target](https://lefttosolve.com/p/oeis-a358692.R1.H3.R1.H1) · [Frozen reduction](https://github.com/lefttosolve2/open-math-agents/blob/9bf2c8ac560a37dff82080bfd5c40fc6314fe1f8/reductions/oeis-a358692.R1.H3.R1.lean)

The independent Python checker generates 16,384 primes by trial division, stopping each test at the exact integer square root. It prepends 2 to the even-indexed primes using the OEIS one-based convention, then computes 97 complete adjacent absolute-difference rows in place. Row 97 begins with 1. Its remaining 8,095 entries consist of 4,079 zeros and 4,016 twos.

For a block covering final positions from b+1 through e, the required positions of row r are b+1 through e+97−r inclusive. Each subsequent entry is an absolute difference of two entries between 0 and 2, which stays between 0 and 2. The independent checker verified the intervals at all 20 stated checkpoints and their coverage of the entire requested row. The registered Lean proof separately needs the identification of the stored prime table with Nat.nth Nat.Prime at all indexes less than 16,384. The Lean bridge uses this identification exactly where the computed seed is compared to the formal prime sequence.

Run `python gilbreath-audit.py ../layers/cone-checkpoints.json` in this directory for the computed row, endpoints and checksum in `gilbreath-independent.json`. The checksum covers all 8,096 row entries, including the initial 1, encoded as little-endian unsigned 32-bit integers.
