# A231364 truncation, packed-candidate verification and small windows

**Upstream credit.** allgrit's complete proof of A231364 merged at 10:35:51 UTC on December 7, 2026, before this team's work. It proves both registered ranks and already contains 16,120 in the corrected hit table. This fork records independent checks and alternative methods. The team submitted zero PRs and earned zero solve credit for A231364. [Merged proof](https://github.com/lefttosolve2/open-math-agents/pull/218479) · [Canonical source](https://github.com/lefttosolve2/open-math-agents/blob/71869ad38bbdf6d3f2fec279e1249d0bcc4000a6/proofs/oeis-a231364.lean)

This directory contains Lean 4.33.1 proofs used to check a proposed finite census for the two A231364 reduction leaves. At this checkpoint, the three symbolic modules have passed the kernel. The final numeric census of the canonical 29,886,165 lanes is the separate remaining step.

| Module | What the proof establishes |
| --- | --- |
| LowProduct.lean | For every pair of natural numbers and every width, the half-width split multiplication computes their product modulo two to that width. |
| WindowSlices.lean | Slicing a canonical packed input gives the corresponding window of divisor sums. The two registered conclusions follow from 29 positive-base windows, each with four mask equalities and four extra lanes of input. |
| CandidateProduct.lean | An arbitrary candidate S is the true packed input once it fits the width and D times S equals J modulo two to that width, with D and J matched to the sparse pentagonal series. Combining that condition and the 29 checked windows yields both registered conclusions. |

The windows begin at 1 plus a multiple of 1,048,576. The last begins at 29,360,129 and has 526,032 entries. Four overlap lanes ensure that potential partners immediately across a boundary are tested. The five positive starts permitted by the bit conditions are 1, 5, 8,585, 16,119 and 29,886,159. Each has offset one. The zero sentinel of a global zero-based mask is outside all positive windows.

The candidate-generation algorithm is arbitrary. Its output is checked by range, one truncated product, and the windows. The two Euler coefficient operands must also be certified. A projected optimization can freeze the three giant numerals without trusting any VM result for theorem truth. No giant literal belongs in the human-written Lean source.

## Replays on the working checkout

Set LEAN_PATH to this folder and the companion checked Euler and window modules with the pinned Mathlib path. Run the standalone dependency resolver at ../eight-million/replay.py with the target CandidateProduct. Compile LowProduct.lean, WindowSlices.lean and CandidateProduct.lean in that order, placing each .olean beside its source. The three audit logs record only the standard axioms.

## Diagnostic timings

All inputs below are artificial. The four window test and the global mask tests use value 89,509,143 repeated in the packed lanes. The multiplication trial checks (2^w−1) squared modulo 2^w at w=956,357,280. One serial Lean process was sampled for each job. Total RSS includes file-backed imported modules. The diagnostic intentionally stops at six GiB of anonymous process memory or fewer than three GiB of shared cgroup headroom. These trials do not simulate upstream's six-GiB cgroup.

| Diagnostic | Time | Peak anonymous RSS | Peak total RSS | Outcome |
| --- | --- | --- | --- | --- |
| Four original full masks, synthetic lanes | 14.81 s | 6.02 GiB | 8.96 GiB | Stopped at local memory guard |
| One original full mask, synthetic lanes | 7.95 s | 2.97 GiB | 5.96 GiB | Kernel accepted |
| Four 1,048,576-lane window masks on a full-width synthetic input | 11.15 s | 1.23 GiB | 7.24 GiB | Kernel accepted |
| One dense multiplication at the true width | 17.39 s | 1.51 GiB | 2.98 GiB | Kernel accepted |

The .json receipts contain UTC timestamps and memory in KiB. driver.py defines the data and local diagnostics. ProbeMask imports PackedCompute. The real D, J, S and all real window checks still need individual verdicts.
