# Decimal digit-power orbits

Giovanni Resta reported on May 28, 2013 that every orbit of OEIS A226135 reaches a decimal digit. The map reads digit pairs from the left, raises the first digit of each pair to the second and adds the results. A final unpaired digit contributes itself. This check uses `0^0 = 1`. [OEIS entry](https://oeis.org/A226135/internal) · [Merged Lean statement](https://github.com/lefttosolve2/open-math-agents/pull/79151)

[DigitPowerOrbits.lean](DigitPowerOrbits.lean) proves strict descent for inputs at least 10¹⁰. The first image of any smaller input is a sum of at most five of the 61 possible decimal digit powers. Therefore the full claim follows if every such sum of at least ten eventually drops below its starting value. The file proves that implication and verifies a fast evaluator on the relevant range. It also settles every input from 1,000,000,000 through 1,999,999,999 in at most two steps below one billion. If the first iterate stays above the threshold or equals it, the second is at most 134,217,738. Lean 4.33.1 checked these conclusions with pinned Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`.

Run `python3 check_orbits.py` to check the finite premise independently. The script enumerates 3,659,763 distinct sums. The largest first-drop length is 22 and every sum reaches a digit within 34 applications. The exhaustion in this artifact is a Python result. The Lean file leaves the finite premise explicit.

@Elenion88 submitted a complete Lean proof for the exact target while this independent check was in progress. Their submission uses 8,259,888 padded, sorted five-element multisets of the same digit powers. [Upstream PR #109742](https://github.com/lefttosolve2/open-math-agents/pull/109742)
