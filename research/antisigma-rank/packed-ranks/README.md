# Recovering both ranks from four packed masks

PackedComparison proves that the lane operations test each equality in parallel. PackedEvaluation gives the splitting, shifting, bounding and closed-form identities for packing 32-bit coefficients. BandMask identifies each relevant mask bit with the original antisigma equality at a distance of 1, 2, 3 or 4. BandRank converts the four masks for a correct full divisor-sum stream into the registered rank statements H1 and H2 of A231364.R1.

The final Lean theorem `AntisigmaPacked.both_from_packed` assumes that the input integer packs the actual divisor sums up to the specified truncation and that four explicit mask equalities hold. Each implication compiles in the pinned project. The prerequisites include the canonical finite-search reduction and the registered Lean statements for both ranks. The unbounded comparison outside four neighbors was discharged earlier. The complete concrete arithmetic evaluations for the actual input are required to close both registered claims.

Run `bash replay.sh` with the pinned Mathlib cache on LEAN_PATH and the project's Lean 4.33.1 on PATH. The script recreates the original statement, parent and symbolic dependencies in a fresh directory. See [the complete mathematical context and sources](../README.md).
