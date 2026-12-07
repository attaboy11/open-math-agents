import HyperbolaWindow
import LocalCompute
namespace LocalSigma
open Finset LocalCompute AntisigmaPacked

private def geom (C m : ℕ) := ∑ j ∈ range m, C^j
private def moment (C m : ℕ) := ∑ j ∈ range m, j*C^j

private theorem balances (C m : ℕ) (hC : 1<C) :
    (C-1)*geom C m + 1 = C^m ∧
    (C-1)*moment C m + geom C m + C^m = m*C^m+1 := by
  induction m with
  | zero => simp [geom,moment]
  | succ m ih =>
    have hg : geom C (m+1)=geom C m+C^m := sum_range_succ _ _
    have hw : moment C (m+1) = moment C m + m*C^m := sum_range_succ _ _
    have hc : C-1+1 = C := by omega
    rw [hg,hw,pow_succ]
    constructor
    · nlinarith only [ih.1,congrArg (fun v:ℕ => v*C^m) hc]
    · nlinarith only [ih.2,congrArg (fun v:ℕ => v*(C^m*m)) hc]

private theorem geom_calc (C m : ℕ) (hC : 1<C) :
    (C^m-1)/(C-1) = geom C m := by
  have h := (balances C m hC).1
  have hx : C^m-1=(C-1)*geom C m := by omega
  rw [hx, Nat.mul_div_cancel_left _ (by omega)]

private theorem moment_calc (C m : ℕ) (hC : 1<C) :
    (m*C^m+1-(geom C m+C^m))/(C-1) = moment C m := by
  have h := (balances C m hC).2
  have hx : m*C^m+1-(geom C m+C^m)=(C-1)*moment C m := by omega
  rw [hx, Nat.mul_div_cancel_left _ (by omega)]

private theorem weighted_add (q lo C m : ℕ) (hq : q≤lo) :
    (∑ j ∈ range m, pairWeight q (lo+j)*C^j) +
       (if q=lo ∧ 0<m then q else 0) = (q+lo)*geom C m + moment C m := by
  have each (j:ℕ) : pairWeight q (lo+j)*C^j + (if j=0 then (if q=lo then q else 0) else 0) =
      (q+lo)*C^j+j*C^j := by
    by_cases same : q=lo+j
    · have h0 : j=0 := by omega
      have he : q=lo := by omega
      simp [h0,he,pairWeight]
    · have lt : q<lo+j := by omega
      by_cases jz : j=0
      · simp [jz] at same
        simp [jz,pairWeight, hq, show q<lo by omega, same]
      · simp [jz,pairWeight,lt,lt.le,Nat.add_mul,Nat.add_assoc]
  have correction : (∑ j ∈ range m, if j=0 then (if q=lo then q else 0) else 0) =
      (if q=lo ∧ 0<m then q else 0) := by rw [sum_ite_eq']; simp; split_ifs <;> omega
  rw [← correction,←sum_add_distrib]
  simp_rw [each]
  rw [sum_add_distrib,←Finset.mul_sum]
  rfl

private theorem shift32 (a e : ℕ) : a <<< (32*e) = a*radix^e := by
  rw [Nat.shiftLeft_eq,pow_mul]

theorem row_correct (A T q : ℕ) (hq : 0<q) :
    row A T q = ∑ b ∈ Icc (firstPartner A q) (T/q), pairWeight q b*radix^(q*b-A) := by
  let a := firstPartner A q
  let m := T/q+1-a
  let C := radix^q
  have ha : q≤a := le_max_left ..
  have haBase : A≤q*a := (firstPartner_le hq |>.mp (le_refl a)).2
  have hC : 1<C := Nat.one_lt_pow hq.ne' (by decide)
  rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
  change _ = ∑ j ∈ range m, pairWeight q (a+j)*radix^(q*(a+j)-A)
  have sep (j:ℕ) : q*(a+j)-A = q*a-A+q*j := by rw [Nat.mul_add]; omega
  have fr (j:ℕ) : pairWeight q (a+j)*radix^(q*(a+j)-A) =
      (pairWeight q (a+j)*C^j)*radix^(q*a-A) := by
    rw [sep,pow_add,pow_mul]
    dsimp [C]
    ring
  simp_rw [fr]
  rw [←Finset.sum_mul]
  have hew : weighted q a = pairWeight q a := by
    by_cases he : q=a
    · simp [weighted,pairWeight,he]
    · simp [weighted,pairWeight,he,ha, show q<a by omega]
  have hpow (e:ℕ) : pow32 e=radix^e := by simp [pow32,shift32]
  change (if m=0 then 0 else if m=1 then weighted q a <<< (32*(q*a-A)) else
    (((q+a)*((pow32 (q*m)-1)/(pow32 q-1))+
     (m*pow32 (q*m)+1-((pow32 (q*m)-1)/(pow32 q-1)+pow32 (q*m)))/(pow32 q-1)-
     (if q=a then q else 0)) <<< (32*(q*a-A)))) = _
  by_cases hm : m=0
  · simp [hm]
  by_cases hm' : m=1
  · simp [hm',shift32,hew]
  · rw [if_neg hm,if_neg hm',shift32,hpow,hpow,pow_mul]
    change (((q+a)*((C^m-1)/(C-1))+(m*C^m+1-((C^m-1)/(C-1)+C^m))/(C-1)-
      (if q=a then q else 0))*_)=_
    rw [geom_calc _ _ hC,moment_calc _ _ hC]
    have sum := weighted_add q a C m ha
    simp only [and_iff_left (Nat.pos_of_ne_zero hm)] at sum
    rw [←sum,Nat.add_sub_cancel]
#print axioms row_correct
end LocalSigma
