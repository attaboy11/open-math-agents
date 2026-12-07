# Rational current verification

These Lean modules use Lean 4.33.1 and the registry's pinned Mathlib. They connect the integer arithmetic used for the exceptional ordered-partition ranks to the rational current equations.

| File | Checked statement |
| --- | --- |
| IntervalCurrent.lean | Signed division bounds, lower bounds for a trial factor and upper bounds for a residual from pointwise enclosures. |
| ExactResidual.lean, SumResidual.lean | The natural truncated subtraction used for each positive residual is exactly the rational positive part after multiplication by the positive common denominator. The identity also holds for the sum over all columns. |
| RowScaling.lean | An exact multiple of every row denominator expresses all conductances and row means with a common denominator. |
| BipartiteSoundness.lean | On a connected rational bipartite network with balanced demand, an error budget strictly below the product of the minimum conductance and a lower bound on each trial factor implies an exact voltage with every factor positive. The fine voltage equals the weighted coarse mean. |
| SupportExtension.lean | A solution on supported compositions extends to every native tuple, including isolated vertices and zero weights. |
| MaskSystem.lean | Each supported equation, including the clipped demand, reindexes in both directions through the fixed-cardinality cut-set bijection. |
| ScaleSystem.lean | Multiplying both ranks' masses by one positive constant preserves every solvability condition with the same clipping multiplier and voltage. |

The current perturbation uses the earlier CutCurrent and NetworkExistence proofs. The support and mask modules use RegisteredCuts and WeightedMasks from the companion bridge directory. In the complete packet, bridge/FullMaskEquivalence.lean joins the two implications to recover the exact registered two-rank statement. The finite numerical certificates and their proofs of coverage are separate dependencies for applying these results to a given rank.

Run `./replay.sh` with `LEAN_PATH` pointing to pinned Mathlib and the compiled RegisteredCuts and WeightedMasks modules, including their transitive dependencies. Set `NETWORK_DIR` to the directory containing the earlier CutCurrent.lean and NetworkExistence.lean, and set `LEAN_BIN` if needed. The script builds these sources in a new directory and prints the axioms.
