# Counting repeated square-plus-factorial representations

Let $X<(K+1)!$. The number of integers $0\le n\le X$ with at least two representations $n=x^2+i!$, with $x\ge0$ and $i\ge1$, is at most

$$
\sum_{1\le i<j\le K}\tau(j!-i!),
$$

where $\tau(d)$ counts the positive divisors of $d$. The theorem `rarity_bounded_indices` also works for any $X,K$ when only representations of indices at most $K$ are counted. [Formal bounds](Rarity.lean)

For fixed $i<j$, two representations give $(x-y)(x+y)=j!-i!$. Choosing the divisor $u=x-y$ determines $x+y$ and hence $n$. Summing the per-pair upper bounds also counts integers that admit more than one pair of indices. The resulting finite bound leaves the extremal question in OEIS A358074 open. [Underlying representation and factor-pair definitions](../FiniteCriterion.lean) · [OEIS A358074](https://oeis.org/A358074)

`Rarity.lean` imports the archive’s `FiniteCriterion` module. To replay in the pinned Mathlib environment, compile `../FiniteCriterion.lean` to `FiniteCriterion.olean`, place its directory on `LEAN_PATH`, and then run `lean Rarity.lean`.
