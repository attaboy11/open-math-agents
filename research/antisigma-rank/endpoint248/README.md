# A231364 at the upper endpoint

For each integer from 29,885,913 through 29,886,160, the canonical predicate P holds exactly at 29,886,159 and 29,886,160. P quantifies over every distinct positive mate. The four-neighbor theorem in the parent folder reduces this global question to 256 consecutive values, including the four neighbors on each side of the interval. Region.lean proves the equivalence in the original predicate and AuditRegion.log records the three standard axioms.

The calculation supplies prime factorizations and divisor sums for indices 29,885,909 through 29,886,164. SegmentKernel justifies the divisor-sum calculation from a factorization. PrimeGcd and BatchPrime use small-prime checks and inverses modulo factorials to verify prime factors in batches. CachedEndpoint verifies the table and its close pairs. Region extends this finite classification to the unrestricted mate predicate. The Python script independently sums complementary divisor pairs directly and finds exactly one matching pair within distance four.

Run `bash replay.sh` with the pinned Mathlib cache on LEAN_PATH and the project’s Lean 4.33.1 on PATH. The script recreates all parents and endpoints in a fresh directory, checks the final axiom list, and replays the independent complement-pair calculation.

The five-row external census and the sources of the underlying sequence and formal statement are credited in [the parent research note](../README.md). The unbounded lower-bound theorem locating the ninth and tenth sequence entries still requires all preceding eligible indices.
