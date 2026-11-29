import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

namespace SignedPartitions
open PowerSeries

def factor {R : Type} [Zero R] (k : ℕ) (e : ℕ → R) : PowerSeries R :=
  PowerSeries.mk fun m => if k ∣ m then e (m/k) else 0

abbrev F₂ := ZMod 2
def oddPartFactor (k : ℕ) : PowerSeries F₂ := factor k (fun _ => 1)

theorem modTwoFactor (k : ℕ) (e : ℕ → ℤ) (h : ∀ j, e j = 1 ∨ e j = -1) :
    PowerSeries.map (Int.castRingHom F₂) (factor k e) = oddPartFactor k := by
  ext m
  rw [PowerSeries.coeff_map]
  simp only [factor, oddPartFactor, PowerSeries.coeff_mk]
  split_ifs with hkm
  · rcases h (m/k) with h1 | h1 <;> rw [h1] <;> rfl
  · simp

/-- The full signed partition product has the same mod-two coefficients for every allowed choice. -/
theorem parity_independent (ε : ℕ → ℕ → ℤ) (h : ∀ k j, ε k j = 1 ∨ ε k j = -1)
    (S : Finset ℕ) :
    PowerSeries.map (Int.castRingHom F₂) (∏ k ∈ S, factor k (ε k)) =
      ∏ k ∈ S, oddPartFactor k := by
  rw [map_prod]
  exact Finset.prod_congr rfl (fun k _ => modTwoFactor k (ε k) (h k))

theorem denominator_factor (k : ℕ) (hk : 0 < k) :
    (1 - PowerSeries.X ^ k) * oddPartFactor k = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_one]
  simp only [oddPartFactor, factor, PowerSeries.coeff_mk]
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst n; simp [Nat.not_le.mpr hk]
  · rw [if_neg (Nat.ne_of_gt hn)]
    by_cases h : k ≤ n
    · rw [if_pos h]
      have he : k ∣ n-k ↔ k ∣ n := by
        constructor
        · intro hd; have := Nat.dvd_add hd (dvd_refl k); rwa [Nat.sub_add_cancel h] at this
        · intro hd; exact Nat.dvd_sub hd (dvd_refl _)
      simp [he]
    · have hnot : ¬k ∣ n := fun hd => h (Nat.le_of_dvd hn hd)
      simp [h,hnot]

abbrev Poly := Polynomial F₂
noncomputable def D : Poly := ∏ k ∈ Finset.Icc 1 9, (1 - Polynomial.X ^ k)

theorem one_sub_pow_divides {a b : ℕ} (hab : a ∣ b) :
    (1 - (Polynomial.X : Poly)^a) ∣ (1 - Polynomial.X^b) := by
  obtain ⟨t,rfl⟩ := hab
  simpa only [pow_mul] using one_sub_dvd_one_sub_pow ((Polynomial.X : Poly)^a) t

theorem frob (j : ℕ) :
    (1 - (Polynomial.X : Poly)^315)^(2^j) = 1 - Polynomial.X^(315*(2^j)) := by
  rw [sub_pow_expChar_pow (p := 2) _ _ j, one_pow, pow_mul]

theorem factor_dvd (k : ℕ) (hk : k ∈ Finset.Icc 1 9) :
    1 - (Polynomial.X : Poly)^k ∣ (1 - Polynomial.X^315)^(k.gcd 32) := by
  obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hk
  obtain ⟨j, hj⟩ : ∃ j : Fin 4, k.gcd 32 = 2^j.val := by
    interval_cases k <;> decide
  rw [hj, frob]
  apply one_sub_pow_divides
  rw [← hj]
  interval_cases k <;> decide

set_option maxRecDepth 80000 in
theorem denominator_divides : D ∣ 1 - (Polynomial.X : Poly)^10080 := by
  have h := Finset.prod_dvd_prod_of_dvd (fun k => 1-(Polynomial.X : Poly)^k)
    (fun k : ℕ => (1-Polynomial.X^315)^(k.gcd 32)) factor_dvd
  rw [Finset.prod_pow_eq_pow_sum, show (∑ k ∈ Finset.Icc 1 9, k.gcd 32) = 21 by decide] at h
  have hh : D ∣ (1-(Polynomial.X : Poly)^315)^(2^5) := dvd_trans h (pow_dvd_pow (1-(Polynomial.X : Poly)^315) (show 21 ≤ 2^5 by decide))
  have eqN (j N : ℕ) (he : 315 * 2^j = N) :
      (1-(Polynomial.X : Poly)^315)^(2^j) = 1 - Polynomial.X^N :=
    (frob j).trans (congrArg (fun n : ℕ => 1-(Polynomial.X : Poly)^n) he)
  exact (eqN 5 10080 (by decide)) ▸ hh

noncomputable def P : PowerSeries F₂ := ∏ k ∈ Finset.Icc 1 9, oddPartFactor k

theorem denominator_inverts : (↑D : PowerSeries F₂) * P = 1 := by
  change (Polynomial.coeToPowerSeries.ringHom D) * P = 1
  unfold D P
  rw [map_prod, ← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro k hk
  simpa using denominator_factor k (Finset.mem_Icc.mp hk).1

private theorem deg_one_sub (k : ℕ) :
    (1 - (Polynomial.X : Poly)^k).natDegree = k := by
  rw [← neg_sub, Polynomial.natDegree_neg, ← Polynomial.C_1]
  exact Polynomial.natDegree_X_pow_sub_C

theorem period_of_dvd (T : ℕ) (hT : 0 < T) (h : D ∣ 1 - (Polynomial.X : Poly)^T) : ∀ n, PowerSeries.coeff (n+T) P = PowerSeries.coeff n P := by
  obtain ⟨q,hq⟩ := h
  have hbig : (1-(Polynomial.X : Poly)^T) ≠ 0 := by
    intro h
    have a := deg_one_sub T
    rw [h, Polynomial.natDegree_zero] at a
    omega
  have hdq : D * q ≠ 0 := by rwa [← hq]
  obtain ⟨hd,hne⟩ := mul_ne_zero_iff.mp hdq
  have hD : 1 ≤ D.natDegree := by
    have h := Finset.dvd_prod_of_mem (fun k : ℕ => 1-(Polynomial.X : Poly)^k)
      (show 1 ∈ Finset.Icc 1 9 by decide)
    exact (deg_one_sub 1) ▸ Polynomial.natDegree_le_of_dvd h hd
  have hdeg := deg_one_sub T
  rw [hq,Polynomial.natDegree_mul hd hne] at hdeg
  have hpol := congrArg Polynomial.coeToPowerSeries.ringHom hq
  have hser : (1-(PowerSeries.X : PowerSeries F₂)^T) * P = (q : PowerSeries F₂) := by
    calc
      _ = ((D : PowerSeries F₂)*q) * P := by
        congr 1
        simpa using hpol
      _ = q * ((D : PowerSeries F₂) * P) := by ac_rfl
      _ = _ := by rw [denominator_inverts,mul_one]
  intro n
  have hc := congrArg (PowerSeries.coeff (n+T)) hser
  rw [sub_mul,one_mul,map_sub,PowerSeries.coeff_X_pow_mul',
    if_pos (by omega), Nat.add_sub_cancel, Polynomial.coeff_coe,
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),sub_eq_zero] at hc
  exact hc

theorem parity_period (n : ℕ) : PowerSeries.coeff (n + 10080) P = PowerSeries.coeff n P :=
  period_of_dvd _ (by decide) denominator_divides n

theorem signed_parity_period (ε : ℕ → ℕ → ℤ)
    (h : ∀ k j, ε k j = 1 ∨ ε k j = -1) (n : ℕ) :
    ((PowerSeries.coeff (n+10080)
      (∏ k ∈ Finset.Icc 1 9, factor k (ε k)) : ℤ) : F₂) =
    ((PowerSeries.coeff n
      (∏ k ∈ Finset.Icc 1 9, factor k (ε k)) : ℤ) : F₂) := by
  have hm : PowerSeries.map (Int.castRingHom F₂)
      (∏ k ∈ Finset.Icc 1 9, factor k (ε k)) = P :=
    parity_independent ε h _
  have hperiod := parity_period n
  rw [← hm, PowerSeries.coeff_map, PowerSeries.coeff_map] at hperiod
  exact hperiod

#print axioms signed_parity_period

end SignedPartitions
