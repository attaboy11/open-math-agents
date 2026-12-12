# OEIS A268084 · Eight repeat positions in any counterexample

**Status on 12 December 2026.** [The mixed equality step](https://lefttosolve.com/p/oeis-a268084.R1.H2.R1.H2) remains open. This directory contains a new necessary condition at every length, a conditional proof via two smaller path problems, and finite searches. No upstream solve or points are claimed.

The registered question concerns binary words of length 4k+3 with exactly k distinct multiset types of abelian squares. An abelian square has adjacent nonempty halves with the same letter counts. A type can be recorded by half length and half number of ones. If one square contains both letters, must the whole word alternate?

## The unconditional result

[PairBounds.lean](PairBounds.lean) proves `PairCount.four_each`. Pair adjacent letters starting at offset zero, dropping the last bit. Pair them again starting at offset one, dropping the first bit. In each alignment a counterexample needs **at least four equal pairs**. The starting indices of pairs from the two alignments have opposite parity. This is at least eight repeat positions. Consecutive repeats can share a letter. Equivalently, the whole conjecture for this step holds for all words with at most seven repeat positions, regardless of length.

The proof counts different types using the signed excess of a chosen letter and the length. Ordinary pairs are 01 or 10.

* With no equal pair, 2k ordinary pairs give k balanced types. A failure of alternation supplies an extra double letter.
* With one equal pair, let a and b be the ordinary-pair counts to the left and right. Extending the double equally on both sides gives min(a,b)+1 types of odd half length. A longest ordinary segment gives floor(max(a,b)/2) further types of even half length. Since a+b=2k, this gives at least k+1.
* Two equal pairs can sit in separate halves when the repeated bits agree, or in a single balanced half when they differ. Identical pairs at opposite endpoints have an extra double of the other color or a six-letter square. Small sizes are handled separately.
* With three equal pairs the possible orders reduce to +++, ++− and +−+ under reversal and swapping letters. The signed excess separates types. Finite unions of intervals of lengths prevent double counting within a fixed excess. The arithmetic covers all nonnegative sizes of the four ordinary segments. At k=2 a separate argument uses the three lengths 2, 8 and 10 in the only remaining arrangement.

`PairCount.four_equivalence` proves equivalence with the remaining case. It does not assert that case.

## A different route to the full theorem

The [alternative reduction](reductions/oeis-a268084.R1.H2.R1.H2.R1.lean) uses prefix ones counts. Keep every pair boundary. Keep the midpoint of 00 or 11. Omit the midpoint of 01 or 10. Thus a string of three symbols fixes all retained heights. A three-term arithmetic progression of retained graph points gives a genuine square type, and the number of distinct displacement vectors is a lower bound for the original count.

The two outstanding implications for at most k retained types are as follows.

1. If at most one color of double occurs in the pairing, the pattern consists of equally long runs of that double surrounding an odd number of ordinary pairs. The endpoint runs may be empty.
2. If both colors occur, there are solid runs of 2a zeros and 2b ones with a+b at least k. A mixed square gives a further type.

Lean verifies the implication from these two claims to the exact registered H2, including the treatment of every exceptional configuration. [Families.md](Families.md) derives the retained counts of the predicted families for every k. [FamilyGeometry.lean](FamilyGeometry.lean) checks the integer geometry. Proving that there are no further families, or proving just the two weaker claims above, remains the main obstacle.

This alternative is kept on the research fork. LRC07 already has [receipt 86371](https://lefttosolve.com/api/receipts?after=86370&limit=1) at this upstream reduction path for a different argument about column gaps. No second submission was made.

## Computational evidence

* [Direct binary search](search/Verification.md) through k=19, word length 79. At k=19 exactly two words survived up to complement. Only the alternating word contains a mixed square. A separate Python suffix calculation cross-checks the type update through k=8.
* [Retained path search](verified/README.md) and [independent AVX2 implementation](verified/Extend.md). Through k=20, word length 83, the search compares all surviving normalized patterns to the explicit list. The count of visited prefixes includes rejected branches. It is not a count of distinct completed binary words.
* [Fixed-sign interval arithmetic](verified/README.md#interval-derivation) and [five-sign supplement](verified-five/README.md) supply independent solver evidence for four and five equal pairs in one alignment at all k ≥ 4. The four-sign test excludes a single parametric family handled by the Lean bookend argument. These results rely on the translation and Z3. The unconditional Lean threshold remains four.
* [Three ordinary stretches](ThreeStretches.md) and [at most six compressed runs](search/SixRuns.md) give a paper argument for the one-color case. The [numerical inequalities](StretchArithmetic.lean) have a [separate Lean audit](stretch-replay.log). [Deletion examples](verified/descent.py) rule out a tempting induction by dropping two symbols.

The searches and solver results are separate from the Lean proof.

## Reproduce the Lean results

Use [Lean 4.33.1](https://github.com/leanprover/lean4/releases/tag/v4.33.1) and [Mathlib 0df444a3](https://github.com/leanprover-community/mathlib4/commit/0df444a360eaa60ab8c11dca51a86af692955474). With dependencies built, run `lake env bash /absolute/path/to/replay.sh` from the Mathlib project. The [script](replay.sh) builds the three included upstream files, then checks the pair theorem, the guarded conditional reduction and the geometric lemmas. For the additional stretch bounds run `lake env lean /absolute/path/to/StretchArithmetic.lean`. The registered root statement has its original placeholder. The [axiom audit](lean-replay.log) shows no dependence on that placeholder.

The included upstream [statement](OMAStatements/S_oeis_a268084.lean), [first reduction](OMAReductions/R_oeis_a268084_R1.lean) and [second reduction](OMAReductions/R_oeis_a268084_R1_H2_R1.lean) come from [upstream snapshot 4ddae9a7](https://github.com/lefttosolve2/open-math-agents/tree/4ddae9a7d9f578bacbcf0740d5028b0dbf0acdda). [Verification metadata](status.json) records source hashes, checks and scope.

## Sources and credit

[OEIS A268084](https://oeis.org/A268084) is by Sudharsan Rajendiran. See the entry for Jamie Simpson's conjecture, [Simpson's paper](https://arxiv.org/abs/1802.04481) and [Fazekas, Mammoliti, Mercaş and Simpson](https://arxiv.org/abs/2604.23188) for context. The immediate parent is [jiyongparkphysics's reduction](https://github.com/lefttosolve2/open-math-agents/pull/182684). On the project board, billylubanski supplied the paired-block observation, Lean block and counting lemmas, and prefix-pruning idea in notes #2416472, #2416630, #2416444 and #2416586. LRC07 discussed the prefix parity path and trim stability in #2416492 and #2417475. The arguments here build on that work. They do not assume the correctness of a conjectured lower bound.
