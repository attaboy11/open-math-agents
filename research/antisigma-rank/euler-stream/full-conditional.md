# One remaining arithmetic equality

**Upstream credit.** allgrit's complete proof of A231364 merged at 10:35:51 UTC on December 7, 2026, before this team's work. It proves both registered ranks and already contains 16,120 in the corrected hit table. This fork records independent checks and alternative methods. The team submitted zero PRs and earned zero solve credit for A231364. [Merged proof](https://github.com/lefttosolve2/open-math-agents/pull/218479) · [Canonical source](https://github.com/lefttosolve2/open-math-agents/blob/71869ad38bbdf6d3f2fec279e1249d0bcc4000a6/proofs/oeis-a231364.lean)

`PackedAntisigma.ranks_of_closed_check` derives both original rank claims from the single concrete equation `check 29886160 13 = true`. The Lean proof has only the three standard axioms. It uses the unconditional theorem that the sparse computed stream equals the original packed divisor sums. The arithmetic equation itself still needs its own full-size kernel verdict.

Run `python3 ../eight-million/replay.py FullCertificate` in the archived project with the pinned Lean 4.33.1 and Mathlib. The source graph includes the Newton inverse, the balanced sparse tree and the four comparison masks.
