# A225538 and the orbit from 8877

To take one step, add one to the current integer and add the decimal reversal of that result to itself. Vladimir Shevelev introduced A225538. Peter J. C. Moses recorded its conjectured first six zero terms and tabulated the finite values. The registry statement asks which seeds from 0 through 3983 ever reach a palindrome after at least one step. [OEIS entry](https://oeis.org/A225538) · [Moses’s table](https://oeis.org/A225538/b225538.txt) · [Registry statement](https://lefttosolve.com/p/oeis-a225538)

## Lean results

1. Every seed in the stated range except 1895, 1985, 2894, 2984, 3893 and 3983 reaches a palindrome within 23 positive steps. The independent exact enumeration finds that 1996 and 2995 take all 23 steps and both reach 34754666645743. [Signed proof](https://github.com/attaboy11/open-math-agents/blob/55990c6472269c3c40f9106225ec9de6174f4dff/proofs/oeis-a225538.R1.H1.lean)
2. Those six seeds all map to 8877 on their first step. The reduction proves the registered statement from the finite bound and the hypothesis that every iterate of 8877 is nonpalindromic. This infinite-orbit question remains open. [Signed reduction](https://github.com/attaboy11/open-math-agents/blob/19602e28dc9f30574f21c60b1ecf84f03fc830f0/reductions/oeis-a225538.R1.lean)

Lean 4.33.1 checked both files with the original target declarations and narrower imports from the pinned Mathlib cache. The project linter accepted both files. Both axiom audits reported only `propext`, `Classical.choice` and `Quot.sound`. The full aggregate Mathlib import was unavailable in the local check.

## Exact finite computations

The Python program verifies the finite classification independently with integer division and decimal reversal.

```sh
python3 verify_finite.py
```

The C++ program represents the orbit value as an array of decimal digits. It checks for a palindrome at each index before taking another step, including both interval endpoints. Starting at 8877, no palindrome occurred at indices 0 through 100,000. The value at index 100,000 has 42,740 digits. A separate Python integer implementation matched the value at index 1,000.

```sh
c++ -std=c++17 -O2 check_orbit.cpp -o /tmp/a225538-orbit
/tmp/a225538-orbit seed.txt 1000 /tmp/a225538-1000.txt
cmp /tmp/a225538-1000.txt checkpoint_1000.txt
/tmp/a225538-orbit checkpoint_1000.txt 100000 /tmp/a225538-100000.txt
cmp /tmp/a225538-100000.txt checkpoint_100000.txt
sha256sum checkpoint_100000.txt
```

The checkpoint consists of the step index and its decimal value on separate lines. Its SHA-256 is `2022d6adaa362eabb7a0dd72a1daf9c4c337ed079a1fa8e8dfc94882aaedad1f`. To continue the search, pass `checkpoint_100000.txt`, a larger final index and a new output path to the executable.
