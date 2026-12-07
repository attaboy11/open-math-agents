import Mathlib

namespace PentReview
open Finset
abbrev NineColor := Fin 9 → Fin 9 → Fin 9 → Bool
abbrev Good (h : NineColor) (a b c d : Fin 9) : Prop :=
  h a b c = h a b d ∧ h a c d = h b c d

/-- A sorted five-set is convex once its five increasing quadruples pass the local test. -/
theorem five (h : NineColor) {a b c d e : Fin 9} (ab : a<b) (bc : b<c) (cd : c<d) (de : d<e)
    (h₀ : Good h a b c d) (h₁ : Good h a b c e) (h₂ : Good h a b d e)
    (h₃ : Good h a c d e) (h₄ : Good h b c d e) :
    ∃ S : Finset (Fin 9), S.card = 5 ∧
      ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, ∀ l ∈ S, i<j → j<k → k<l →
        h i j k = h i j l ∧ h i k l = h j k l := by
  refine ⟨{a,b,c,d,e}, ?_, ?_⟩
  · have ha : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e := by omega
    have hb : b ≠ c ∧ b ≠ d ∧ b ≠ e := by omega
    have hc : c ≠ d ∧ c ≠ e := by omega
    have hd : d ≠ e := by omega
    simp [ha.1,ha.2.1,ha.2.2.1,ha.2.2.2,hb.1,hb.2.1,hb.2.2,hc.1,hc.2,hd]
  · intro i hi j hj k hk l hl hij hjk hkl
    simp only [mem_insert,mem_singleton] at hi hj hk hl
    rcases hi with rfl|rfl|rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl|rfl|rfl <;>
      first | omega | skip
    all_goals rcases hk with rfl|rfl|rfl|rfl|rfl <;> first | omega | skip
    all_goals rcases hl with rfl|rfl|rfl|rfl|rfl <;> first | assumption | omega
end PentReview
#print axioms PentReview.five
