import HalfParity
import SymmetryWitness
import CornerBound

/-! Exact maxima for half-turn-invariant V-pentomino packings on the two boards.
The eight-hole estimate is diptobiswas' corner argument in merged reduction A214294.R2. -/
namespace A214294Extrema
open Finset OMA.S_oeis_a214294 A214294Finite

def halfSizes (n : ℕ) : Set ℕ :=
  {k | ∃ F, IsPacking n F ∧ (∀ s ∈ F, s.image (halfTurn n) ∈ F) ∧ F.card = k}

theorem upper_with_corners {n : ℕ} (hn : 18 ≤ n)
    {F : Finset (Finset (ℕ × ℕ))} (h : IsPacking n F) : 5*F.card + 8 ≤ n*n := by
  have hh := A214294Corner.eight_holes hn h
  have hs := A214294Glue.covered_subset_board h
  change F.biUnion id ⊆ (range n) ×ˢ (range n) at hs
  have harea := A214294Area.area_bound h
  rw [Finset.card_sdiff_of_subset hs, Finset.card_product, Finset.card_range,
      A214294Area.covered_card h] at hh
  omega

set_option maxRecDepth 10000 in
theorem half_sharp34 : IsGreatest (halfSizes 34) 228 := by
  constructor
  · exact ⟨pieces fourfold34, fourfold34_packing.1, half_of_quarter closed34,
      count_of_cert fourfold34_cert⟩
  · rintro k ⟨F, hF, rot, rfl⟩
    have he := half_even (by decide : Even 34) hF rot
    have ha := upper_with_corners (by decide : 18 ≤ 34) hF
    omega

set_option maxRecDepth 10000 in
theorem half_sharp36 : IsGreatest (halfSizes 36) 256 := by
  constructor
  · exact ⟨pieces fourfold36, fourfold36_packing.1, half_of_quarter closed36,
      count_of_cert fourfold36_cert⟩
  · rintro k ⟨F, hF, rot, rfl⟩
    have he := half_even (by decide : Even 36) hF rot
    have ha := upper_with_corners (by decide : 18 ≤ 36) hF
    omega

end A214294Extrema
#print axioms A214294Extrema.half_sharp34
#print axioms A214294Extrema.half_sharp36
