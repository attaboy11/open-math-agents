import Mathlib

namespace ElectricalFlow
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- On any weighted undirected finite graph, each oriented edge current is bounded
by the sum of the positive injections, for every potential. -/
theorem edge_current_le_supply (w : V → V → ℚ) (hn : ∀ i j, 0 ≤ w i j)
    (hs : ∀ i j, w i j = w j i) (f : V → ℚ) (u v : V) :
    w u v * (f u - f v) ≤ ∑ i, max 0 (∑ j, w i j * (f i - f j)) := by
  classical
  let J (i j : V) := w i j * (f i - f j)
  let U : Finset V := univ.filter (fun i => f u ≤ f i)
  let d (i : V) := ∑ j, J i j
  change J u v ≤ ∑ i, max 0 (d i)
  have supply : 0 ≤ ∑ i, max 0 (d i) := sum_nonneg (fun i _ => le_max_left _ _)
  by_cases hv : f u ≤ f v
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (hn u v) (sub_nonpos.mpr hv)) supply
  have hu : u ∈ U := by simp [U]
  have hv' : v ∈ Uᶜ := by
    exact mem_compl.mpr (fun h => hv (by simpa [U] using h))
  have cross {i j} (hi : i ∈ U) (hj : j ∈ Uᶜ) : 0 ≤ J i j := by
    have h1 : f u ≤ f i := by simpa [U] using hi
    have h2 : f j < f u := by simpa [U] using hj
    exact mul_nonneg (hn i j) (sub_nonneg.mpr (le_trans h2.le h1))
  have skew (i j : V) : J i j = - J j i := by
    unfold J
    rw [hs i j]
    ring
  have inner : ∑ i ∈ U, ∑ j ∈ U, J i j = 0 := by
    have h : (∑ i ∈ U, ∑ j ∈ U, J i j) = -(∑ i ∈ U, ∑ j ∈ U, J i j) := by
      calc
        _ = ∑ i ∈ U, ∑ j ∈ U, -J j i := sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => skew i j))
        _ = -(∑ i ∈ U, ∑ j ∈ U, J j i) := by simp [sum_neg_distrib]
        _ = _ := by rw [sum_comm]
    linarith
  have cut : ∑ i ∈ U, ∑ j ∈ Uᶜ, J i j = ∑ i ∈ U, d i := by
    unfold d
    simp_rw [← sum_add_sum_compl U (J _)]
    rw [sum_add_distrib, inner, zero_add]
  calc
    J u v ≤ ∑ j ∈ Uᶜ, J u j := single_le_sum (fun j hj => cross hu hj) hv'
    _ ≤ ∑ i ∈ U, ∑ j ∈ Uᶜ, J i j := single_le_sum (fun i hi => sum_nonneg (fun j hj => cross hi hj)) hu
    _ = ∑ i ∈ U, d i := cut
    _ ≤ ∑ i ∈ U, max 0 (d i) := sum_le_sum (fun i _ => le_max_right _ _)
    _ ≤ ∑ i, max 0 (d i) := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => le_max_left _ _)

end ElectricalFlow

#print axioms ElectricalFlow.edge_current_le_supply
