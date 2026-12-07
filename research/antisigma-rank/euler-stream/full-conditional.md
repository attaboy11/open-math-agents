# One remaining arithmetic equality

`PackedAntisigma.ranks_of_closed_check` derives both original rank claims from the single concrete equation `check 29886160 13 = true`. The Lean proof has only the three standard axioms. It uses the unconditional theorem that the sparse computed stream equals the original packed divisor sums. The arithmetic equation itself still needs its own full-size kernel verdict.

Run `python3 ../eight-million/replay.py FullCertificate` in the archived project with the pinned Lean 4.33.1 and Mathlib. The source graph includes the Newton inverse, the balanced sparse tree and the four comparison masks.
