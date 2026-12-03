import Mathlib

namespace GridPacket

/-- Twice the oriented area in the notation (horizontal coordinates, heights). -/
def D (a b c u v w : ℝ) : ℝ := (b-a)*(w-u) - (c-a)*(v-u)

private theorem combo {m p q a b c : ℝ} (hm : 0 < m) (hp : 0 < p) (hq : 0 < q)
    (h : m*b = p*a + q*c) :
    (0 < a → 0 < c → 0 < b) ∧ (¬ 0 < a → ¬ 0 < c → ¬ 0 < b) := by
  constructor
  · intro ha hc
    exact (mul_pos_iff_of_pos_left hm).1 (h ▸ add_pos (mul_pos hp ha) (mul_pos hq hc))
  · intro ha hc hb
    have hn : p*a + q*c ≤ 0 := add_nonpos
      (mul_nonpos_of_nonneg_of_nonpos hp.le (le_of_not_gt ha))
      (mul_nonpos_of_nonneg_of_nonpos hq.le (le_of_not_gt hc))
    exact (not_lt_of_ge hn) (h ▸ mul_pos hm hb)

private theorem sign_middle {a b c : ℝ} (pos : 0 < a → 0 < c → 0 < b)
    (neg : ¬ 0 < a → ¬ 0 < c → ¬ 0 < b) (h : decide (0 < a) = decide (0 < c)) :
    decide (0 < b) = decide (0 < a) := by
  by_cases ha : 0 < a
  · have hc : 0 < c := of_decide_eq_true (h.symm.trans (decide_eq_true ha))
    simp [ha, pos ha hc]
  · have hc : ¬ 0 < c := of_decide_eq_false (h.symm.trans (decide_eq_false ha))
    simp [ha, neg ha hc]

private theorem sign_rule : ∀ a b c d : Bool, (a = d → b = a) → (a = d → c = a) →
    (a = c → b = a) → ((a == b && b == c) || (a == b && c == d) || (b == c && c == d)) = true := by
  decide

/-- The four lexicographic orientations of any four ordered points change sign at most once. -/
theorem at_most_one_change (a b c d u v w z : ℝ) (hab : a < b) (hbc : b < c) (hcd : c < d) :
    let A := decide (0 < D a b c u v w)
    let B := decide (0 < D a b d u v z)
    let C := decide (0 < D a c d u w z)
    let E := decide (0 < D b c d v w z)
    ((A == B && B == C) || (A == B && C == E) || (B == C && C == E)) = true := by
  dsimp only
  let a0 := D a b c u v w
  let b0 := D a b d u v z
  let c0 := D a c d u w z
  let d0 := D b c d v w z
  change ((decide (0 < a0) == decide (0 < b0) && decide (0 < b0) == decide (0 < c0)) ||
    (decide (0 < a0) == decide (0 < b0) && decide (0 < c0) == decide (0 < d0)) ||
    (decide (0 < b0) == decide (0 < c0) && decide (0 < c0) == decide (0 < d0))) = true
  have ⟨bpos,bneg⟩ := combo (sub_pos.mpr hbc) (sub_pos.mpr (hbc.trans hcd)) (sub_pos.mpr hab)
    (show (c-b)*b0 = (d-b)*a0 + (b-a)*d0 by dsimp [b0,a0,d0,D]; ring)
  have ⟨cpos,cneg⟩ := combo (sub_pos.mpr hbc) (sub_pos.mpr hcd) (sub_pos.mpr (hab.trans hbc))
    (show (c-b)*c0 = (d-c)*a0 + (c-a)*d0 by dsimp [c0,a0,d0,D]; ring)
  have ⟨middle_pos,middle_neg⟩ := combo (sub_pos.mpr (hab.trans hbc))
    (sub_pos.mpr (hab.trans (hbc.trans hcd))) (sub_pos.mpr hab)
    (show (c-a)*b0 = (d-a)*a0 + (b-a)*c0 by dsimp [b0,a0,c0,D]; ring)
  exact sign_rule _ _ _ _ (sign_middle bpos bneg) (sign_middle cpos cneg)
    (sign_middle middle_pos middle_neg)

end GridPacket

#print axioms GridPacket.at_most_one_change
