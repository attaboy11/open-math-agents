import Mathlib.Data.Nat.Basic
namespace OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1
def H4 : Prop := ∀ (r : Fin 217 → Bool) (p : Nat), 120 ≤ p → p ≤ 122 →
    r 108 = false → r (Fin.ofNat 217 p) = true →
    (∀ i : Fin 217, 108 < i.val → i.val < p → r i = false) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 16, 0 < d.val ∧ ∀ t : Fin 14,
      r (Fin.ofNat 217 (217 - (14 - t.val) * d.val)) = false
end OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1
