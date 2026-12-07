import HyperbolaClosed
namespace LocalSigma
open Finset LocalCompute AntisigmaPacked

theorem tree_interval (A T Q s h : ℕ) :
    tree A T Q s h = ∑ q ∈ Ico s (s+2^h), if q≤Q then row A T q else 0 := by
  induction h generalizing s with
  | zero => simp [tree,Nat.Ico_succ_singleton]
  | succ h ih =>
    rw [tree]
    split_ifs with skip
    · symm
      apply sum_eq_zero
      intro q hq
      exact if_neg (by have := (mem_Ico.mp hq).1; omega)
    · rw [ih,ih,show s+2^h+2^h = s+2^(h+1) by rw [pow_succ]; omega,
          sum_Ico_consecutive (fun q => if q≤Q then row A T q else 0)
            (Nat.le_add_right _ _) (show s+2^h≤s+2^(h+1) by exact Nat.add_le_add_left (Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_succ h)) s)]

theorem tree_full (A T Q h : ℕ) (cover : Q≤2^h) :
    tree A T Q 1 h = ∑ q ∈ Icc 1 Q, row A T q := by
  rw [tree_interval,←sum_filter]
  apply sum_congr _ (by simp)
  ext q
  simp only [mem_filter,mem_Ico,mem_Icc]
  omega

/-- Exact independently recomputable block of the base-2³² divisor-sum sequence.
The only geometric conditions are a positive start and a bound on the square root
of its last index. No previous block is used. -/
theorem tree_pack (A l Q h : ℕ) (pos : 0<A)
    (cap : A+l-1<(Q+1)^2) (cover : Q≤2^h) :
    tree A (A+l-1) Q 1 h = pack l (fun j => ArithmeticFunction.sigma 1 (A+j)) := by
  rw [tree_full _ _ _ _ cover]
  calc
    _ = ∑ q ∈ Icc 1 Q, ∑ b ∈ Icc (firstPartner A q) ((A+l-1)/q),
        pairWeight q b*radix^(q*b-A) := by
      apply sum_congr rfl
      intro q hq
      exact row_correct _ _ _ (mem_Icc.mp hq).1
    _ = _ := by
      rw [←window_lambert _ pos cap,pack_sum,←Ico_add_one_right_eq_Icc,sum_Ico_eq_sum_range]
      have he : A+l-1+1-A=l := by omega
      rw [he]
      apply sum_congr rfl
      intro i hi
      rw [Nat.add_sub_cancel_left,Nat.mul_comm]

theorem mask_tree_pack (A l Q h : ℕ) (pos : 0<A) (cap : A+l+3<(Q+1)^2)
    (cover : Q≤2^h) :
    tree A (A+l+3) Q 1 h = pack (l+4) (fun j => ArithmeticFunction.sigma 1 (A+j)) := by
  have he : A+(l+4)-1=A+l+3 := by omega
  rw [←he] at cap ⊢
  exact tree_pack _ _ _ _ pos cap cover

#print axioms tree_pack
end LocalSigma
