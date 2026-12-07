# Exact A231364 census through eight million

For every natural number up to **8,000,000**, the registered unrestricted collision predicate holds exactly at the eight previously identified terms. Consequently the ninth term lies strictly above 8,000,000 and at most 29,886,159. These statements compile unconditionally and their audits use propext, Classical.choice and Quot.sound.

`NumeralFast8000000.lean` verifies the concrete packed masks with the Lean kernel. `Checked8M.lean` transports that result to the canonical comparison. `PrefixFromCheck.lean` and `EightMillion.lean` apply the Euler/divisor-sum identification and the global partner bound, then convert the result to an exact interval for the ninth term. The numerical certificate took 22.77 seconds on the recorded machine. The proof quantifies over all positive possible mates, including those outside the eight-million prefix.

Run `python3 replay.py` with project Lean 4.33.1 on PATH and its pinned Mathlib libraries on LEAN_PATH. Use `python3 replay.py --plan` to inspect the full source dependency order. The concrete equality for the remaining interval is still required to certify the ninth and tenth exact ranks. [Source of sequence and original registered claims](../README.md).
