import PackedEvaluation
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic

namespace LocalSigma
open Finset

/-- Contribution of the factor pair q ≤ b. A square root counts once. -/
def pairWeight (q b : ℕ) : ℕ := if q≤b then q + (if q<b then b else 0) else 0

private theorem sigma_pairs (n : ℕ) : ArithmeticFunction.sigma 1 n =
    ∑ p ∈ n.divisorsAntidiagonal, pairWeight p.1 p.2 := by
  classical
  have sep (a b : ℕ) : pairWeight a b = (if a≤b then a else 0) + (if a<b then b else 0) := by
    unfold pairWeight
    split_ifs <;> omega
  simp_rw [sep]
  rw [sum_add_distrib, Nat.sum_divisorsAntidiagonal (fun a b => if a≤b then a else 0),
    Nat.sum_divisorsAntidiagonal' (fun a b => if a<b then b else 0), ← sum_add_distrib,
    ArithmeticFunction.sigma_one_apply]
  apply sum_congr rfl
  intro q _
  split_ifs <;> omega

theorem sigma_small_factors {n Q : ℕ} (hn : 0 < n) (cap : n<(Q+1)^2) :
    ArithmeticFunction.sigma 1 n = ∑ q ∈ Icc 1 Q, if q∣n then pairWeight q (n/q) else 0 := by
  rw [sigma_pairs]
  symm
  apply sum_bij_ne_zero (fun q _ _ => (q,n/q))
  · intro q hq h
    by_cases hd : q ∣ n
    · exact Nat.mem_divisorsAntidiagonal.mpr ⟨Nat.mul_div_cancel' hd, hn.ne'⟩
    · simp [hd] at h
  · intro q _ _ r _ _ he
    exact congrArg Prod.fst he
  · rintro ⟨q,b⟩ hp h
    have hprod := (Nat.mem_divisorsAntidiagonal.mp hp).1
    change q*b=n at hprod
    have hq : 0<q := Nat.pos_of_ne_zero (Nat.left_ne_zero_of_mem_divisorsAntidiagonal hp)
    have hqb : q≤b := by
      by_contra hc
      simp [pairWeight,hc] at h
    have hQ : q≤Q := by
      by_contra! hc
      have hmin : Q+1 ≤ q := by omega
      have hlt := Nat.mul_le_mul hmin (hmin.trans hqb)
      rw [pow_two] at cap
      omega
    have hd : q ∣ n := ⟨b,hprod.symm⟩
    have he : n/q=b := by rw [←hprod,Nat.mul_div_cancel_left _ hq]
    refine ⟨q, mem_Icc.mpr ⟨hq,hQ⟩, ?_, ?_⟩
    · simpa [hd,he] using h
    · simp [he]
  · intro q _ h
    by_cases hd : q∣n
    · simp [hd]
    · simp [hd] at h

/-- Smallest factor partner b with q ≤ b and A ≤ q*b. -/
def firstPartner (A q : ℕ) : ℕ := max q ((A+q-1)/q)

theorem firstPartner_le {A q b : ℕ} (hq : 0<q) :
    firstPartner A q ≤ b ↔ q≤b ∧ A≤q*b := by
  rw [firstPartner, max_le_iff, Nat.div_le_iff_le_mul_add_pred hq]
  have eq : b*q=q*b := Nat.mul_comm .. 
  omega

theorem factor_window (A T q B : ℕ) (hq : 0<q) :
    (∑ n ∈ Icc A T, (if q∣n then pairWeight q (n/q) else 0)*B^(n-A)) =
      ∑ b ∈ Icc (firstPartner A q) (T/q), pairWeight q b * B^(q*b-A) := by
  symm
  apply sum_bij_ne_zero (fun b _ _ => q*b)
  · intro b hb _
    have hi := mem_Icc.mp hb
    exact mem_Icc.mpr ⟨(firstPartner_le hq |>.mp hi.1).2, by
      have := (Nat.le_div_iff_mul_le hq).mp hi.2
      simpa [Nat.mul_comm] using this⟩
  · intro q₁ _ _ q₂ _ _ he
    exact Nat.eq_of_mul_eq_mul_left hq he
  · intro n hn h
    by_cases hd : q∣n
    · obtain ⟨b,rfl⟩ := hd
      have hqb : q≤b := by
        by_contra hc
        simp [pairWeight,hc,Nat.mul_div_cancel_left _ hq] at h
      refine ⟨b, mem_Icc.mpr ⟨(firstPartner_le hq).mpr ⟨hqb,(mem_Icc.mp hn).1⟩,?_⟩, ?_, rfl⟩
      · apply (Nat.le_div_iff_mul_le hq).mpr
        simpa [Nat.mul_comm] using (mem_Icc.mp hn).2
      · simpa [Nat.mul_div_cancel_left _ hq] using h
    · simp [hd] at h
  · intro b _ h
    simp [Nat.mul_div_cancel_left _ hq]

theorem window_lambert {A T Q : ℕ} (B : ℕ) (pos : 0<A) (cap : T<(Q+1)^2) :
    (∑ n ∈ Icc A T, ArithmeticFunction.sigma 1 n*B^(n-A)) =
      ∑ q ∈ Icc 1 Q, ∑ b ∈ Icc (firstPartner A q) (T/q), pairWeight q b*B^(q*b-A) := by
  calc
    _ = ∑ n ∈ Icc A T, ∑ q ∈ Icc 1 Q, (if q∣n then pairWeight q (n/q) else 0)*B^(n-A) := by
      apply sum_congr rfl
      intro n hn
      rw [sigma_small_factors (Q:=Q) (pos.trans_le (mem_Icc.mp hn).1)
        ((mem_Icc.mp hn).2.trans_lt cap), sum_mul]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro q hq
      exact factor_window _ _ _ _ (mem_Icc.mp hq).1

#print axioms window_lambert
end LocalSigma
