import Mathlib

/-! A one-row lower bound for the Schur pair conductance in bdharris26's
`sparse_edge_bound` (PR 207043), using the normalized (21,15) certificate. -/
open Finset

namespace Reviewed21

theorem pair_floor {S T : Type*} [Fintype S] (w : S → ℚ) (c : S → T → ℚ)
    (hw : ∀ u, 0 < w u) (hc : ∀ u v, 0 ≤ c u v)
    (s : S) (i j : T) (hrow : w s ≤ 2048)
    (hi : 3/2 ≤ c s i) (hj : 3/2 ≤ c s j) :
    1/1024 ≤ ∑ u, c u i * c u j / w u := by
  have hp : (3/2 : ℚ)*(3/2) ≤ c s i * c s j :=
    mul_le_mul hi hj (by norm_num) (hc s i)
  have row : 1/1024 ≤ c s i*c s j/w s := (le_div_iff₀ (hw s)).mpr (by linarith)
  apply row.trans
  exact single_le_sum (fun u _ => div_nonneg (mul_nonneg (hc u i) (hc u j)) (hw u).le) (mem_univ s)

theorem cost_budget (strain absoluteResidual : ℚ)
    (ht : strain ≤ 1/5) (hr : absoluteResidual ≤ 1/1500) :
    strain + absoluteResidual / (1/1024) < 1 := by
  linarith

end Reviewed21

#print axioms Reviewed21.pair_floor
#print axioms Reviewed21.cost_budget
