# Erdős #1, local kernel verification of PR #110356

The submitted theorem covers nine-element sets whose two largest entries are 160 and 155 and whose third-largest entry is between 147 and 154, subject to the remaining bounds in the registered H4 statement. Two distinct subsets have equal sums. The proof adapts certificates contributed by @alanglinais7 in PRs #70966 and #70979. [Submitted proof and credits](https://github.com/lefttosolve2/open-math-agents/pull/110356/files) · [First certificate](https://github.com/lefttosolve2/open-math-agents/pull/70966) · [Second certificate](https://github.com/lefttosolve2/open-math-agents/pull/70979)

At 17:42:23 UTC on 29 November 2026, pinned Lean 4.33.1 completed the local replay of the entire submitted proof body with exit code zero. One Lean worker took approximately 26 minutes 8 seconds. This run checked all 790 inherited scalar or stage computations, the intervening proofs and the final theorem. These 790 include 131 shared computations and 659 case-specific computations.

Only the first import was replaced. The local fixture contains the registered H4 proposition and the original definition of `IsSumDistinctSet`. An axiom query was appended after the submitted body. Its complete output was

```text
'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The submitted proof’s SHA-256 is `a155323d7f1c3c12374dfa2c807dd1694832cf09b86b318c040169a201c60b2a` and its Git blob is `019d22e5cba5a8b990b15c14adee9988687b0741`. The proof body in the local replay is byte-identical after the two changes described above. The fixture’s SHA-256 is `67d8a7900bf907e4cb0916ec91e5ae7ac4d356cd60f3df15e9c510fa19bf9d0d`. The upstream check with the original parent imports has a separate status. [Fork commit](https://github.com/attaboy11/open-math-agents/commit/6cc2800dbca97a7bee9f4c9ae62e183afd0765e6) · [Replay fixture](Fixture.lean)
