# Replaying the Lean results for Erdős 1052

11 December 2026 · [Registered parent](https://github.com/lefttosolve2/open-math-agents/pull/219757) · [Previous archive](../erdos1052-divisor-cost/README.md)

This follow-up concerns the third hypothesis H3 of AaronChapman's reduction. The problem asks for a uniform bound, at each fixed even exponent e, on the number of Mersenne primes in the finite support. H3 remains unresolved.

| Result | Proof and scope |
|---|---|
| Individual successors | [Half-exponent bound at any depth](half/README.md) and [square-root improvement for powers of two](branch/PRECISION.md) |
| Multiple vertices | [A simultaneous bound for an antichain](branch/ANTICHAIN.md), including a sum bound on Mersenne exponents |
| Selecting a minimum-cost family | [Composite quotients and exclusion of large Wagstaff vertices](roots/README.md) |
| Several infinite chains | [Polynomial bound on merged cumulative shifts](chains/variation.md) conditional on a scaled product identity. A chosen pair of chains need not satisfy this identity on its own. |

The [review](branch/REVIEW-AFFINE.md) includes a finite example at r = 1433. The [chain notes](chains/product_count.md), [asymmetric bound](chains/asymmetric.md), [odd-lag observation](chains/OddMask.md), [finite graphs](chains/ray_bounds.md) and [modular detours](chains/detour.md) are complementary work outside Lean. See the [chain review](chains/REVIEW.md) for its scope.

## Independent replay

Check out this directory along with its sibling erdos1052-divisor-cost. In the pinned Lean 4.33.1 project with Mathlib, from a writable directory in that project, run the following. Use the path to this directory as ARCHIVE.

    python3 "$ARCHIVE/replay.py"
    lake env lean -j1 Combined.lean > local.log
    diff "$ARCHIVE/integrated.log" local.log

[replay.py](replay.py) verifies the SHA-256 of the previous 5,297-line file, then combines its contents with six extension files in dependency order, dropping their redundant imports. The result begins with import Mathlib and contains the unchanged registered H3 statement. This avoids relying on exported local object files. The [receipt](receipt.json) records compilation of 7,520 lines including 115 axiom queries, all using only propext, Classical.choice and Quot.sound. The [transcript](integrated.log) includes all 85 earlier audits and 30 additional ones. These are local research results without a submission to the upstream checker.

The source credits include the prime forests of futurum-dev, VestigeClub and adammcarter, the cyclotomic normalization of remuonageru and the earlier contributors identified in the source files. The earlier argument that excludes a single chain does not establish irrationality for products of two chains. The minimum-cost argument rules out certain Wagstaff primes (2ˢ+1)/3. It leaves the Mersenne primes 2ᵐ−1 in the actual question.
