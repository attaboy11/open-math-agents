import MaskWeights

namespace ReviewedMask
open CutIncidence

theorem checkCol_weight {m : ℕ} (hc : Check21.checkCol m) :
    (Check21.col m % 1024) * Check21.partProd 20 m 1 = 60480 := by
  simp only [Check21.checkCol, Bool.and_eq_true, beq_iff_eq] at hc
  tauto

theorem checkRow_weight {m : ℕ} (hr : Check21.checkRow m) :
    (Check21.row m % 2048) * Check21.partProd 20 m 1 = 60480 := by
  simp only [Check21.checkRow, Bool.and_eq_true, beq_iff_eq] at hr
  tauto

theorem checked_col_multinomial (A : List ℕ) (hp : ∀ a∈A, 0<a) (ht : A.sum=21)
    (hc : Check21.checkCol (MaskCode.enc (mask A))) :
    Nat.factorial 21 / (A.map Nat.factorial).prod =
      844757641728000 * (Check21.col (MaskCode.enc (mask A)) % 1024) :=
  weight21 A hp ht (checkCol_weight hc)

theorem checked_row_multinomial (A : List ℕ) (hp : ∀ a∈A, 0<a) (ht : A.sum=21)
    (hr : Check21.checkRow (MaskCode.enc (mask A))) :
    Nat.factorial 21 / (A.map Nat.factorial).prod =
      844757641728000 * (Check21.row (MaskCode.enc (mask A)) % 2048) :=
  weight21 A hp ht (checkRow_weight hr)
end ReviewedMask

#print axioms ReviewedMask.checked_col_multinomial
#print axioms ReviewedMask.checked_row_multinomial
