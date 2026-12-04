import PackingGlue

/-! Each packing of the registered five-cell tiles covers five times as many cells as it has pieces. -/
namespace A214294Area
open Finset OMA.S_oeis_a214294 A214294Glue

theorem card_tile {n : ℕ} {s : Finset (ℕ × ℕ)} (hs : s ∈ placements n) :
    s.card = 5 := by
  obtain ⟨i,j,a,b,_,_,ha,hb,rfl⟩ := hs
  have tr : translateTile i j (vCells 0 0 a b) = vCells i j a b := by
    simpa using translate_vCells i j 0 0 a b
  rw [← tr]
  change ((vCells 0 0 a b).image (shift i j)).card = 5
  rw [card_image_of_injective _ (shift_injective i j)]
  interval_cases a <;> interval_cases b <;> decide

theorem covered_card {n : ℕ} {F : Finset (Finset (ℕ × ℕ))} (h : IsPacking n F) :
    (F.biUnion id).card = 5 * F.card := by
  classical
  rw [card_biUnion h.2]
  calc
    _ = ∑ _s ∈ F, 5 := sum_congr rfl fun s hs => card_tile (h.1 s hs)
    _ = _ := by simp [Nat.mul_comm]

theorem area_bound {n : ℕ} {F : Finset (Finset (ℕ × ℕ))} (h : IsPacking n F) :
    5 * F.card ≤ n*n := by
  have hs := card_le_card (covered_subset_board h)
  change (F.biUnion id).card ≤ ((range n) ×ˢ (range n)).card at hs
  simpa only [covered_card h, card_product, card_range] using hs
end A214294Area
