import AtMostTwelve
import FifthPower

/-! Bounds for the least exponent cutoff that covers this one infinite progression. -/
namespace A217157ClassBounds
open OMA.S_oeis_a217157

def Covers (K : ℕ) : Prop :=
  ∀ n : ℕ, n % 2048000 = 1552895 →
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ K ∧ HasRepeatedDigit (n ^ k)

theorem covers_twelve : Covers 12 := A217157Twelve.class1552895

theorem at_least_five (K : ℕ) (h : Covers K) : 5 ≤ K := by
  obtain ⟨hclass,early,_⟩ := A217157Example.example_fifth
  obtain ⟨k,hpos,hk,repeatDigits⟩ := h 3984912895 hclass
  by_contra! hsmall
  exact early k hpos (by omega) repeatDigits

#print axioms covers_twelve
#print axioms at_least_five
end A217157ClassBounds
