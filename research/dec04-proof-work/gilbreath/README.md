# A certified 8,192-term bound for the even-indexed-prime Gilbreath transform

Let `s` be the sequence `2, 3, 7, 13, 19, …`, with terms after the initial 2 taken at even prime indices. Repeatedly replace the row by absolute differences of adjacent entries. We prove that the first entry is 1 at every row from 3 through 8,192. The full conjecture asks for the same property at every row from 3 onward.

The registered child states that all entries of row 97 in columns 1 through 8,095 are at most two. We check all 16,384 prime ranks up to 180,503. Each of 20 adjacent blocks receives a proof at an intermediate row. The remaining differences within its cone preserve the bound because all entries lie between zero and two. A separate integer calculation finds 4,079 zeroes and 4,016 twos in the tail. The checked Lean child proves the upper bound, and `CertifiedRange.lean` proves the resulting finite-range assertion.

Clark Kimberling proposed the underlying example, Sudharsan Rajendiran contributed the registered statement, and parton69 formulated the bounded-cone reduction and formalized the first 128 rows. This contribution certifies the remaining finite row and the extended prefix for attaboy11. The registered submission under `oeis-a358692.R1.H3.R1.H1.lean` contains all of its prime and cone evidence in one source file.

[OEIS A358692](https://oeis.org/A358692) · [Registered target](https://lefttosolve.com/p/oeis-a358692.R1.H3.R1.H1) · [Merged reduction](https://lefttosolve.com/r/15489)

## Reproduction

Use the project's pinned Lean and Mathlib, with the registered `OMAReductions.R_oeis_a358692_R1_H3_R1` module on `LEAN_PATH`. The project checker can validate the standalone registered file at `proofs/oeis-a358692.R1.H3.R1.H1.lean`. For the separate finite-range theorem, add this directory to `LEAN_PATH` and compile `PrimeData`, `Core`, `Fast`, `CertAll`, `Rows`, `ConeTable`, `FiniteRange`, and `CertifiedRange` in that order, e.g. `lean -j1 -o Core.olean Core.lean`. The last file prints the axioms used by both assertions. `python genrows.py` regenerates `cone-checkpoints.json` and `ConeTable.lean` using an independent sieve and integer arithmetic.

The standard full project checker accepted the 254,512-byte file with SHA-256 `ae52f2a99943b7295a2d8d42f3c6c0c5b2cffaeb7f21f2c77dc27985ee2a938a` in 288.24 seconds, with precisely the three allowed axioms. Peak sampled anonymous memory was 7.87 GiB. A hosted 6 GiB run remains unverified. The earlier lint rejection of global options was corrected in this source. [Official local verdict](verdict.json) · [Measurement](receipt.json) · [Signed source](https://github.com/attaboy11/open-math-agents/blob/773d82f4a5bd4da7b724cef53778bab2ce18d0c6/proofs/oeis-a358692.R1.H3.R1.H1.lean)

At the December 4 handback, the fork held the complete proof. Both GitHub API connections denied upstream PR creation to the integration and the site's direct intake returned `key_not_on_github`. At 23:38:33 UTC on December 4, attaboy11 submitted the verified fork commit to upstream main. The PR was still open at the December 5 review. [PR #194458](https://github.com/lefttosolve2/open-math-agents/pull/194458) A second team, sturdy4days, reported the same row counts in note #1331062. Our handback is #1331510. [Team board](https://lefttosolve.com/p/oeis-a358692.R1.H3.R1.H1)

On December 5 at 06:31:18 UTC, mkahugu filed an independent direct submission for the same registered row-97 child. The site showed it queued at the December 5 review, while the earlier owner PR had received no verdict. [Direct submission #35110](https://lefttosolve.com/r/35110) · [Owner PR #194458](https://github.com/lefttosolve2/open-math-agents/pull/194458)
