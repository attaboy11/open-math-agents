import SymmetricBound
import SymmetryWitness

/-! Two exact maxima for quarter-turn-symmetric V-pentomino packings. -/
namespace A214294Extrema
open Finset OMA.S_oeis_a214294 A214294Finite

def symmetricSizes (n : ℕ) : Set ℕ :=
  {k | ∃ F, IsPacking n F ∧ (∀ s ∈ F, s.image (A214294Sym.turn n) ∈ F) ∧ F.card = k}

set_option maxRecDepth 10000 in
theorem sharp34 : IsGreatest (symmetricSizes 34) 228 := by
  constructor
  · refine ⟨pieces fourfold34, fourfold34_packing.1, closed34, ?_⟩
    exact count_of_cert fourfold34_cert
  · rintro k ⟨F, hF, rot, rfl⟩
    exact symmetric_upper (by decide : Even 34) hF rot

set_option maxRecDepth 10000 in
theorem sharp36 : IsGreatest (symmetricSizes 36) 256 := by
  constructor
  · refine ⟨pieces fourfold36, fourfold36_packing.1, closed36, ?_⟩
    exact count_of_cert fourfold36_cert
  · rintro k ⟨F, hF, rot, rfl⟩
    exact symmetric_upper (by decide : Even 36) hF rot

end A214294Extrema
#print axioms A214294Extrema.sharp34
#print axioms A214294Extrema.sharp36
