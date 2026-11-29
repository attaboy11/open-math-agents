# MathOverflow 151173

The question asks whether the partition generating product for parts 1 through 9 can have coefficients only in `{−1,0,1}` after choosing each sign independently. Write `G(x) = ∏_{k=1}^9 ∑_{j≥0} ε(k,j)x^(kj)`, with every constant term 1. The source multiplies this by `x^9`, so its degree is nine larger than the unshifted degree used below. David S. Newman posed the question. Sudharsan Rajendiran (@SudharsanAnimations) contributed its Lean statement. The parity theorem, the finite search proofs and the enumerator here were developed for @attaboy11 using Codex. The desk received the findings in note #444754. [Original question](https://mathoverflow.net/questions/151173) · [Registered statement](https://github.com/lefttosolve2/open-math-agents/pull/72452) · [Desk note](https://lefttosolve.com/p/mo-151173)

## Every sign choice has the same coefficient parity

Over `F₂`, each factor is the inverse of `1−x^k`. The product therefore has denominator `D = ∏(1−x^k)`. Every factor with `k = 2^v u`, for `u` odd, divides `(1−x^315)^(2^v)`, since each odd part divides 315. Summing the exponents for `k=1,…,9` gives 21. In characteristic two, `D` consequently divides `(1−x^315)^32 = 1−x^10080`. The quotient has degree below 10080, proving that the coefficient parity repeats every 10080 degrees starting at zero. A successful solution would therefore have its zero positions completely prescribed. [Lean proof](Parity.lean)

## Four unrestricted factors and five geometric factors

Choose any four factors to carry unrestricted signs. In the others, allow all plus or alternating signs independently. None of the resulting 4,032 families remains valid through degree 103. A witness reaches degree 102. Its first line records degree 102, the mask 15 for unrestricted factors 1 through 4, and the mask 0 for all-plus geometric factors 5 through 9. Its next nine lines list the signs in increasing multiplicity starting with the constant term. The exhaustive C++ replay visited 149,930,064 states. Its integer coefficients stay within 32-bit range because the ordinary unsigned count for nine parts through degree 103 is at most 4,030,512. [Enumerator](check_four.cpp) · [Degree-102 witness](witness-degree-102.txt)

At degree `n`, a fresh sign exists precisely when `k|n`. Its contribution to the product coefficient is the sign itself because every other constant term is 1. The program computes the known part of the coefficient by successive convolutions, enumerates every combination of fresh signs in the four unrestricted factors, and rejects a branch exactly when its degree-`n` coefficient leaves the allowed set. Higher degree terms can only affect future stages.

To reproduce the exhaustive result, compile and run the enumerator.

```sh
g++ -O3 -std=c++20 check_four.cpp -o /tmp/signed-partitions-check
/tmp/signed-partitions-check
```

## Signs multiplicative in the binary digits of the multiplicity

Suppose each sign sequence factors independently across the binary digits of `j`. In this family its full series is a product of factors `1 ± x^(k·2^b)`. At each weight it suffices to count how many of the signs are positive. A Lean finite search verifies that there is a pattern through degree 21 and none through degree 22. The interface expresses the negative result by quantification over all permitted choices at each weight. [Finite check](BinarySigns.lean) · [Quantified statement](Interface.lean)

**Verification.** Pinned Lean 4.33.1 checked all three Lean files. The axiom report for `signed_parity_period` lists `propext`, `Classical.choice` and `Quot.sound`. From this directory, with the project’s pinned Mathlib on `LEAN_PATH`, replay the checks as follows.

```sh
lean -s 262144 Parity.lean
lean -o BinarySigns.olean BinarySigns.lean
LEAN_PATH=".:$LEAN_PATH" lean Interface.lean
```

The unrestricted nine-factor question remains open. A full existence proof could use compatible sign assignments at all depths and finite branching. A disproof would require a finite obstruction covering all nine unrestricted sequences.
