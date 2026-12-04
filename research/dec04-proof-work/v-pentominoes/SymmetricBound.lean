import PackingArea
import SymmetricOrbit

namespace A214294Extrema
open Finset OMA.S_oeis_a214294

/-- An even square with quarter-turn symmetry accommodates only whole groups of four tiles. -/
theorem four_dvd_card {n : ℕ} (hn : Even n) {F : Finset (Finset (ℕ × ℕ))}
    (h : IsPacking n F) (symm : ∀ s ∈ F, s.image (A214294Sym.turn n) ∈ F) :
    4 ∣ F.card := by
  have hd := A214294Sym.four_dvd_covered hn h symm
  rw [A214294Area.covered_card h] at hd
  omega

/-- This upper bound uses the area and the fourfold symmetry only. -/
theorem symmetric_upper {n : ℕ} (hn : Even n) {F : Finset (Finset (ℕ × ℕ))}
    (h : IsPacking n F) (symm : ∀ s ∈ F, s.image (A214294Sym.turn n) ∈ F) :
    F.card ≤ 4 * ((n*n) / 20) := by
  have ha := A214294Area.area_bound h
  have hd := four_dvd_card hn h symm
  omega

end A214294Extrema
