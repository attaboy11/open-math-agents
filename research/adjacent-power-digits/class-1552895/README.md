# Repeated adjacent digits on one infinite progression

Let $K$ be the least positive integer such that every $n\equiv1{,}552{,}895\pmod{2{,}048{,}000}$ has two equal adjacent decimal digits in some $n^k$ with $1\le k\le K$. Lean proves **$5\le K\le12$**. For the lower bound, the first such power of $3{,}984{,}912{,}895$, a member of the progression, is exactly its fifth. The powers one through four have no adjacent equal digits. The fifth has an equal pair at indices 13 and 14, counting the units digit as index zero. [Uniform bounds](UniformBounds.lean) · [Explicit lower-bound witness](FifthPower.lean) · [Kernel audit](bounds-axioms.log)

The question comes from OEIS A217157 and Chai Wah Wu’s 2019 conjecture. The registered step of mushfique-dgist’s reduction asks for a cutoff of 15 on the union of three residue classes. This proof covers the first class. The other two classes are 464,895 and 1,488,895 modulo 2,048,000. The attaboy11 team obtained the initial class proof and its strengthening using the ground statement’s original definition of consecutive digits. [OEIS A217157](https://oeis.org/A217157) · [Registered three-class step](https://lefttosolve.com/p/oeis-a217157.R1.H4.R1.H1.R1.H1) · [Parent reduction #183097](https://github.com/lefttosolve2/open-math-agents/pull/183097)

Write $n=5(310{,}579+409{,}600z)$ and split $z$ into its 500 residues. For each residue choose an exponent $k$ and adjacent positions $i,i+1$. A change of $z$ by 500 changes $n/5$ by a multiple of 204,800,000. The difference of the two $k$-th powers is therefore divisible by $5^k\cdot204{,}800{,}000$. Each row checks that $10^{i+2}$ divides this number and that the selected digits at the representative are equal. Because $n>10^6$ and $i+1\le6k$, both digits lie inside the number. The 500 witnesses use exponents from 1 to 12. [Original cutoff-15 proof](Cert.lean) · [Stronger cutoff-12 proof](AtMostTwelve.lean) · [Independent arithmetic check](check_digits.py)

Use Python 3 to verify the frozen witnesses independently or the pinned Lean 4.33.1 / Mathlib environment to replay every theorem. Set `LEAN_PATH` to the compiled Mathlib libraries before the Lean replay. The ground statement’s Git blob is `10763b5cad182195a7d524c3a500bf35799a0392`. All four audited declarations use only propositional extensionality, classical choice and quotient soundness.

```sh
python3 check_digits.py
bash replay.sh
```
