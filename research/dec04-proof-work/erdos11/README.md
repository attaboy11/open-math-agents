# A small-prime sieve bound in Erdős #11

Alewawa’s first hypothesis in reduction `Erdos11.erdos_11.R1.H1.R2` asks whether the following sum is at most $2L/5$ for every integer $L\ge8$. For each odd prime $p$, let $r_p$ be the multiplicative order of 2 modulo $p^2$. Define

$$B(L)=\sum_{p\le\sqrt L,\ p\text{ odd prime}}\lceil L/r_p\rceil.$$

The two independent integer computations in this directory establish $B(L)\le321L/1000$ for every integer $8\le L\le281475010265088$. Combined with a published search for Wieferich primes and the tail estimate below, the same bound holds throughout $8\le L<(6.7\times10^{15})^2$. For every integer $L\ge8$, with no upper cutoff on $L$, the same 0.321 bound holds for the contributions of ordinary primes together with 1093 and 3511. The contribution from any further Wieferich primes remains open. [Registered step](https://lefttosolve.com/p/Erdos11.erdos_11.R1.H1.R2.H1) · [Parent reduction](https://lefttosolve.com/r/12478)

## Finite computation

The cutoff is $P=4^{12}=16,777,216$. For every odd prime $p\le P$ the table certifies the least possible order. Its entry $r$ satisfies $2^r=1\pmod {p^2}$ and $2^{r/q}\ne1\pmod {p^2}$ for every prime factor $q$ of $r$. Python computes the exact order modulo $p$ first, then lifts it. C++ starts at $p(p-1)$ modulo $p^2$ and removes factors. The programs use different prime sieves. Their 1,077,870 rows have the same SHA-256 in decimal line format. Rounding every reciprocal upwards to a multiple of $10^{-15}$ gives

$$\sum_{p\le P}1/r_p\le0.320651532371215.$$

Let $B_P(L)$ restrict $B(L)$ to $p\le P$. For $8\le L<1500^2$, the Python program sweeps each change of the integer sum. The C++ verification uses monotonicity on 8,292 intervals or singletons, bounding the sum at the right endpoint against the proposed bound at the left. For $L\ge1500^2$, at most $\sqrt L/2$ odd primes enter the sum. The ceilings therefore add at most $1/(2\sqrt L)\le1/3000$ after division by $L$. This proves $B_P(L)\le0.321L$ for every $L\ge8$. Up to $(P+1)^2-1$, every prime in $B(L)$ is already included.

## Extension by a published prime search

Write $d_p=\operatorname{ord}_p(2)$. An ordinary prime, meaning that $2^{p-1}\not\equiv1\pmod{p^2}$, has $r_p=p d_p$. Indeed $2^{d_p}=1+ap$ with $p\nmid a$, so $2^{d_p}$ has order $p$ modulo $p^2$ by binomial expansion. Dorais and Klyve's peer-reviewed computation rules out any further base-2 Wieferich primes below $K=6.7\times10^{15}$ beyond 1093 and 3511. Both already occur below $P$. [Dorais and Klyve, *A Wieferich Prime Search up to 6.7 × 10¹⁵*](https://cs.uwaterloo.ca/journals/JIS/VOL14/Klyve/klyve3.html)

In $[4^j,4^{j+1})$ put $X=4^j$. For any fixed $d$, each prime of order $d$ divides $2^d-1$. Their product is less than $2^d$, so their number is less than $d/(2j)$ when at least one occurs. Summing $1/(p d_p)$ over $d\le4\cdot2^j$ gives at most $(2/j)2^{-j}$. For larger $d$, use that there are at most $X$ integers coprime to 6 in this interval of length $3X$, to get at most $2^{-j}/4$. Summing from $j=12$ upwards gives

$$\sum_{p>P}\frac1{p d_p}\le\sum_{j\ge12}(2/j+1/4)2^{-j}\le 5/24576.$$

The verified small-prime sum accounts for both known Wieferich primes. For every $L\ge(P+1)^2$, the ordinary-prime tail contributes at most the reciprocal-order estimate, plus rounding already accounted for once across all included primes. The resulting normalized budget, counting the known small primes and every ordinary prime, is at most

$$0.320651532371215+5/24576+1/(2(P+1))<0.321.$$

For $L<K^2$, the published search establishes that this accounts for every prime in the target.

## An implication for infinitely many primes

The accompanying Lean theorem proves that the unrestricted registered hypothesis implies divergence of the reciprocal sum over odd non-Wieferich primes, and hence that there are infinitely many such primes. This is a consequence of precisely this proposed sieve bound. The status of the original Erdős problem is separate. The short argument is that on a Wieferich prime $r_p\mid p-1$, so the hypothesis bounds every finite sum of reciprocal Wieferich primes by $2/5$. Euler’s divergent sum over all primes then gives the result. The file compiled against the registered Lean parent with only `propext`, `Classical.choice`, and `Quot.sound`. [Lean theorem](H1Consequences.lean) · [Compiler receipt](consequences-verdict.json) · [Yuchen Ding, C. R. Math. 357 (2019)](https://doi.org/10.1016/j.crma.2019.05.007)

## Reproduction

Run `python3 verify_budget.py` and compare the output to `budget-result.json`. Compile the independent verifier with `c++ -O2 -std=c++17 independent.cpp -o check`, then run `./check | sha256sum`. Build the registered parent with the project's pinned Lean 4.33.1 toolchain and run `lean H1Consequences.lean` with that module and Mathlib on `LEAN_PATH`. The additional calculation in [ordinary-tail](ordinary-tail/README.md) isolates sufficient and necessary bounds on the unknown Wieferich contribution.
