# Counting carry-free shifts in an odd base

How many integers in one full radix period can be doubled, along with each of several translates, without a carry in the first few digits? This AI-assisted Lean 4 proof gives an exact product for any nonnegative shifts, an exact count for consecutive windows, and all full-period moments of the two-point count. It was developed with Codex for @attaboy11 while investigating the simultaneous conditions in Erdős #396. [Left to Solve assignment](https://lefttosolve.com/p/Erdos396.erdos_396)

## Consecutive windows

Let the base be $b=2h+1$, with $h\ge1$. For $0\le x<b^{d+1}$, test all $w+1$ values $x,x+1,\ldots,x+w$. The number of starts where every value has all its lowest $d+1$ digits at most $h$ is

$$\max(0,h+1-w)(h+1)^d.$$

The low digit of the start must stay in the interval from 0 to $h-w$. Otherwise the window visits digit $h+1$. For a passing start, none of the translations changes the upper digits, each of which has $h+1$ choices. The Lean theorem is `multiCount_consecutive`.

For example, among 125 starting integers from 0 through 124, exactly 9 have three consecutive values whose central binomial coefficients are all indivisible by 5. Four consecutive values give zero starts. This interpretation uses Kummer’s theorem, which identifies the prime valuation of the central binomial coefficient with the number of carries in doubling. The standalone Lean file proves the equivalence to the floor equalities for zero carries; Mathlib supplies Kummer’s theorem separately. [Mathlib theorem](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Data/Nat/Choose/Factorization.lean#L114)

## Arbitrary shifts and additive energy

For a single shift, write $r$ for its low digit. If $r\le h$, the admissible starting digits run from 0 to $h-r$, and adding the shift produces no outgoing carry. If $r>h$, they run from $b-r$ to $h$, and all produce an outgoing carry. For several shifts, intersect these intervals and propagate the carry for each shift to the next digit. The product of the interval sizes gives the full count. This takes one pass over the shifts per digit and avoids enumerating the whole period. See `multiCount_eq_product`.

Write $C_d(t)$ for the count with one shift $t$ in a period of $b^d$. Summing $C_d(t)^m$ over all shifts factors into the $d$th power of the one-digit sum. At $m=2$ this is the additive energy of the digit-restricted set. In bases 3, 5, and 7 the respective energies are $6^d$, $19^d$, and $44^d$. See `pairCount_moments`.

Erdős #396 asks for an integer meeting divisibility conditions across primes with potentially positive valuation requirements. These results describe the zero-carry condition for a fixed base. The simultaneous divisibility problem remains open.

## Reproduce

Run these commands in this directory with Lean 4.33.1 and Python 3.

```sh
lean CarryCorrelation.lean
python3 check_counts.py
```

The Lean source imports only Std and prints the axiom dependencies of its main theorems. The Python check directly enumerates 4,200,383 ordered pairs in 33 periods, checks 92,149 offsets both in the first period and after translation by three periods, checks 47,514 ordered two-offset cases, and tests 114 prime-base consecutive windows using exact integer binomial coefficients. [Lean proof](CarryCorrelation.lean) · [Independent numerical checks](check_counts.py)
