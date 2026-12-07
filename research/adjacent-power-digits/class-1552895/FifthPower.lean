import OMAStatements.S_oeis_a217157
import Mathlib

/-! A member of the progression whose first repeated adjacent digits occur at power five. -/
namespace A217157Example
open OMA.S_oeis_a217157

private lemma no_repeat_of_check (n : ℕ)
    (checked : ∀ j : Fin ((Nat.digits 10 n).length - 1),
      (Nat.digits 10 n).getD j.val 0 ≠ (Nat.digits 10 n).getD (j.val+1) 0) :
    ¬ HasRepeatedDigit n := by
  rintro ⟨i,hi,eq⟩
  apply checked ⟨i,by omega⟩
  simpa [List.getD_eq_getElem, hi, show i < (Nat.digits 10 n).length by omega] using eq

theorem example_fifth :
    let n : ℕ := 3984912895
    n % 2048000 = 1552895 ∧
    (∀ k : ℕ, 1 ≤ k → k ≤ 4 → ¬ HasRepeatedDigit (n ^ k)) ∧
    HasRepeatedDigit (n ^ 5) := by
  dsimp only
  refine ⟨by decide, ?_, ?_⟩
  · intro k hk hmax
    interval_cases k <;> apply no_repeat_of_check <;> decide
  · exact ⟨13, by decide, by decide⟩

#print axioms example_fifth
end A217157Example
