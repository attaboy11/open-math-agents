# A fixed-exponent prime cutoff for Erdős 396

The Lean source proves that the intermediate prime range in the first step of reduction #81395 costs an arbitrarily small proportion of progression positions. It also proves that the remaining large-prime density statement implies that exact first step. The large-prime density statement is open. [Parent reduction](https://github.com/lefttosolve2/open-math-agents/pull/81395)

For fixed integers $k,B,M,C$ with $3\le B$, $k+1<M$, and $C>0$, the theorem `CarryBand.fixed_exponent_unconditional` produces an integer $u\ge2$. For every $T\ge1$ there is a set of exceptions $E\subseteq\{0,\ldots,T-1\}$ with $C|E|\le T$. Outside $E$, every prime $p>B$ with $p^{u+2}\le MT$ satisfies the parent’s cofactor-carry condition for every offset $i\le k$ that has the specified residue. The same exponent works at every length $T$.

The theorem `CarryBand.reduced_to_large_prime_core` proves the implication from `CarryBand.FixedHighCore` to the parent’s exact H1 proposition. The remaining task is to find sets of jointly good positions for primes satisfying $MT<p^{u+2}$, at arbitrarily large lengths, with $(2(k+1)+2)T<B|G|$. Taking $C=B$ and removing $E$ recovers the strict density bound $(2(k+1)+1)T<B|G\setminus E|$. The source includes the exact definitions and quantifiers.

## Reproduce the check

In a Lake environment for Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`, run the following command with the file’s location.

```sh
lake env lean /absolute/path/to/FixedExponentBridge.lean
```

The source imports Mathlib directly. A clean-directory replay used the source alone and the pinned Mathlib build. Both exported theorems reported the axioms `propext`, `Classical.choice`, and `Quot.sound`. Lean reported three unused-argument warnings in the assembled source. The checked source’s SHA-256 is `d0c8eb877e754f536d31dd19953f5029ec5420dca9c73a4ad8e54e6e44e6e797`.

## Sources

- Cameron-Lyons proved the weighted prime reciprocal tail estimate used to choose $u$. The archived proof body is included, with its target identified with the same Lean proposition. [PR #84081](https://github.com/lefttosolve2/open-math-agents/pull/84081) · [Immutable source](https://github.com/lefttosolve2/open-math-agents/blob/8594da7f39d3b0013a117166b5829f75ed6d19fb/proofs/Erdos396.erdos_396.R5.H3.R4.H1.lean)
- Carson1903 proved the variable-depth per-prime upper bound `digit_term_le`. [PR #70274](https://github.com/lefttosolve2/open-math-agents/pull/70274) · [Immutable source](https://github.com/lefttosolve2/open-math-agents/blob/74fc73993389e3986057c7c19cbe11ced7a2106f/reductions/Erdos396.erdos_396.R5.H3.R4.lean)
- The attaboy11 team developed the integer low-digit count and its progression injection in its earlier H2 candidate, then supplied the simultaneous offset bound and fixed-exponent transfer here. [PR #106828](https://github.com/lefttosolve2/open-math-agents/pull/106828) · [Signed source](https://github.com/attaboy11/open-math-agents/commit/6fc5294b05d7e6e03d18bd52bb47969e7f784ebc)
- ZenithRains supplied the original moving-cutoff reduction and H1 statement. [PR #81395](https://github.com/lefttosolve2/open-math-agents/pull/81395)

The registry publishes these Lean sources under Apache License 2.0. The license and upstream notice accompany this file.
