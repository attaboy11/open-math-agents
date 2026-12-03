import Mathlib.Tactic

namespace ElectricalFlow
open Finset

/-- The loads and the potential divergences use opposite residue signs. Their positive
supplies coincide exactly when the signed total is zero. -/
theorem positive_supply_neg {V : Type*} [Fintype V] (r : V → ℚ)
    (zero : ∑ i, r i = 0) : (∑ i, max 0 (-r i)) = ∑ i, max 0 (r i) := by
  have point (i : V) : max 0 (-r i) = max 0 (r i) - r i := by
    rcases le_total 0 (r i) with h|h
    · rw [max_eq_left (by linarith : -r i ≤ 0), max_eq_right h]; ring
    · rw [max_eq_right (by linarith : 0 ≤ -r i), max_eq_left h]; ring
  simp_rw [point]
  rw [sum_sub_distrib, zero, sub_zero]

end ElectricalFlow
