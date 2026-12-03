import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Tactic

open Finset

namespace RankFilter

/-- Positivity of the exact mass in the registered statement, including empty ranks. -/
theorem shape_mass_pos_iff {n k : ℕ} (s : Fin k → Fin (n+1)) :
    0 < (((if (∀ i, 0 < (s i).val) ∧ ∑ i, (s i).val = n then
      n.factorial / (∏ i, (s i).val.factorial) else 0 : ℕ) : ℚ)) ↔
      (∀ i, 0 < (s i).val) ∧ ∑ i, (s i).val = n := by
  classical
  split_ifs with h
  · refine iff_of_true ?_ h
    have hp := Nat.multinomial_pos (univ : Finset (Fin k)) (fun i => (s i).val)
    unfold Nat.multinomial at hp
    rw [h.2] at hp
    exact_mod_cast hp
  · exact iff_of_false (by norm_num) h

/-- An excluded coarse shape whose mass and incoming conductances vanish satisfies its
column equation for any potential and any cap. -/
theorem zero_mass_column {S : Type*} [Fintype S] (c f : S → ℚ) (μ q : ℚ)
    (hc : ∀ s, c s = 0) :
    ∑ s, c s * (1+f s-q) = min 0 (μ * ∑ s, c s) := by
  simp [hc]

end RankFilter
