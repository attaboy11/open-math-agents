# Independent review of the mode 3 tail enumeration

This review covers the mathematical test and specific C++ implementations on the corresponding subsets of `seeds3`. It does not assert a full second replay or any Lean verification. The final run must finish successfully for both inputs, report 77 and 2145 rows respectively, and report zero unresolved states (`alive`).

| File | SHA-256 |
|---|---|
| extra.cpp | 91923e090fc676a2d38794162c9744e564a4d39d3eca701be9be73eedd570362 |
| case3.cpp | 764633e1e320dc690cee8ac381987727c95d55bd32b6c8c5d62a40bbba3b6053 |
| three | c44c41eacb99a7097c07d32f31a2a9579afe656e3f16dfce96c6e87482f6ec9d |
| four | 0e8d591f083eacacc9c0349798df1fb9587f2f5c2dcb885b894fa2ab768a2255 |

## State and interval

The parsed prefix product is L/F, with L = 2ᵗ3ˢ. At a step, the numerator absorbs the powers of 2 and 3 of the successor, while F loses the chosen factors and gains the new prime. The compulsory ternary root, when recognized, remains in F but cannot be used in any later successor. The sorted list f contains only available primes. Each child of the next vertex must be smaller, already present and unused. Allowing other, unidentified source primes as available only enlarges the search.

Let δ = 1−L/(2F), let q be the least prime still to come, and let b be `slack`, zero for `case3`. A prime remains because one reserved supplier is at least 3¹²⁶−1, larger than CAP = 2¹¹⁰. Positivity of the omitted source corrections implies δ > 1/(q+1). For the upper comparison, partition the remainder into paths by connecting each nonsupplier that has a child to one chosen child. Distinct paths start from at most |f| old attachments, at most 2+b new suppliers or distinct new Mersenne starts. Each path contributes at most 2/(q+1) to the deficit. For Mersenne starts the sum is at most 8/(3(q+1)), by summing over odd exponents. Deficits are subadditive under products. Thus, with K = 2|f|+8+2b,

    δ ≤ (K−4/3)/(q+1) + 2⁻ᵃ + 3⁻ᵉ.

The last two terms sum to less than 2⁻¹²⁰⁰. When floor(K/δ) < CAP, one has δ/K > 1/CAP, so the correction is strictly less than δ/K. Consequently q+1 < K/δ without any prior upper bound on q. This justifies both interval endpoints. A larger upper endpoint triggers the unresolved-state count.

## Candidate generation and replay

Every candidate successor has the form 2ⁱ3ʲy with i ≥ 1 and y the product of a subset of f. The sorted recursion stops safely when the next doubled product exceeds the upper endpoint. The bit-length difference is a lower bound on i. For j = 0 parity follows from 2ⁱy ≡ 2 modulo 3. With one ordinary supplier still possible, `extra` separately enumerates every j ≥ 1 and all shifts. The designated root must satisfy q ≡ 1 modulo 8192 and q ≡ 2 modulo 3. Its successor therefore has i = 1. Repeated squaring checks all possible k from 12 to v₂(q−1)−1 for 3^(2ᵏ) ≡ −1 modulo q. This range includes the true exponent by the order condition. Every primality filter is a necessary condition above 1000. Pseudoprimes can add work. The subset mask is protected by a size guard. With the cap above, each path has at most 111 additional terms, at most 55 Mersenne starts are possible and the shift totals remain well within signed 32-bit limits.

The separate Python [sample replay](sample.py) uses exact fractions, unrestricted first shifts and direct combinations of available primes. It verifies the two input partitions and frontier denominators for all 2222 rows. For a spot check place the `seeds3`, `three`, `four`, `extra` and `case3` files in the working directory, using the last two as compiled executables. Run `python3 sample.py` with assertions enabled. The sampled results agree on recursion counts, candidate counts, special-root counts and histograms of the last prime's bit length at positive-deficit nodes.

| Input | First rows | Calls | Candidates | Special roots |
|---|---:|---:|---:|---:|
| three | 7 | 14,910 | 92,078 | 0 |
| four | 8 | 13,588 | 104,254 | 0 |
