import Mathlib

/-! A divisor-sum bound for the finite A231364 search, using the Euler product and eight small primes. -/
namespace AntisigmaSearch
open Finset

private def ratio (p : ℕ) : ℚ := (p:ℚ) / (p-1)

private theorem geoBound {p : ℕ} (hp : 2 ≤ p) (e : ℕ) :
    (∑ j ∈ range (e+1), (p:ℚ)^j) ≤ (p:ℚ)^e * ratio p := by
  have hp' : 2 ≤ (p:ℚ) := by exact_mod_cast hp
  have h := geom_sum_mul (p:ℚ) (e+1)
  rw [ratio, ← mul_div_assoc, le_div_iff₀ (by linarith : (0:ℚ) < p-1), h, pow_succ]
  linarith

theorem sigmaEulerBound {k : ℕ} (hk : k ≠ 0) :
    (↑(∑ d ∈ k.divisors, d) : ℚ) ≤ (k:ℚ) * ∏ p ∈ k.primeFactors, ratio p := by
  have hpow : (∏ p ∈ k.primeFactors, (p:ℚ) ^ k.factorization p) = k := by
    exact_mod_cast Nat.prod_factorization_pow_eq_self hk
  rw [← ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hk]
  push_cast
  simp only [mul_one]
  rw [← hpow, ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod
  · intro p hp
    positivity
  · intro p hp
    exact geoBound (Nat.prime_of_mem_primeFactors hp).two_le _

private def smallPrimes : Finset ℕ := {2,3,5,7,11,13,17,19}

private theorem small_bound : ∀ s ∈ smallPrimes.powerset, ∀ e : Fin 6,
    (∏ p ∈ s, p)*23^e.val ≤ 59772320 →
    (∏ p ∈ s, ratio p) * (23/22 : ℚ)^e.val ≤ 323323/55296 := by
  decide +kernel

private theorem ratioBound {k : ℕ} (hk : 0 < k) (hmax : k ≤ 59772320) :
    (∏ p ∈ k.primeFactors, ratio p) ≤ 323323/55296 := by
  let s := k.primeFactors.filter (fun p => p < 23)
  let t := k.primeFactors.filter (fun p => ¬ p < 23)
  have splitN : (∏ p ∈ s, p) * (∏ p ∈ t, p) = ∏ p ∈ k.primeFactors, p :=
    prod_filter_mul_prod_filter_not k.primeFactors (· < 23) id
  have splitQ : (∏ p ∈ s, ratio p) * (∏ p ∈ t, ratio p) =
      ∏ p ∈ k.primeFactors, ratio p :=
    prod_filter_mul_prod_filter_not k.primeFactors (· < 23) ratio
  have tprod : 23^t.card ≤ ∏ p ∈ t, p := by
    rw [← prod_const]
    exact prod_le_prod' fun p hp => by have := (mem_filter.mp hp).2; omega
  have spr : 0 < ∏ p ∈ s, p := prod_pos fun p hp =>
    (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos
  have budget : (∏ p ∈ s, p) * 23^t.card ≤ 59772320 := calc
    _ ≤ (∏ p ∈ s, p) * ∏ p ∈ t, p := Nat.mul_le_mul_left _ tprod
    _ = ∏ p ∈ k.primeFactors, p := splitN
    _ ≤ k := Nat.le_of_dvd hk (Nat.prod_primeFactors_dvd k)
    _ ≤ _ := hmax
  have card : t.card < 6 := by
    by_contra! bad
    have hx : 23^6 ≤ 23^t.card := Nat.pow_le_pow_right (by norm_num) bad
    have hy : 23^t.card ≤ (∏ p ∈ s, p) * 23^t.card := by
      simpa using Nat.mul_le_mul_right (23^t.card) spr
    norm_num at hx
    omega
  have sub : s ∈ smallPrimes.powerset := by
    apply mem_powerset.mpr
    intro p hp
    have prime : p.Prime := Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
    have bound : p < 23 := (mem_filter.mp hp).2
    interval_cases p <;> norm_num [smallPrimes] at *
  have largeBound : (∏ p ∈ t, ratio p) ≤ (23/22 : ℚ)^t.card := by
    rw [← prod_const]
    apply prod_le_prod
    · intro p hp
      have hz := (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).two_le
      have hz' : (2:ℚ) ≤ p := by exact_mod_cast hz
      exact div_nonneg (by positivity) (by linarith)
    · intro p hp
      have hz : 23 ≤ p := by have := (mem_filter.mp hp).2; omega
      have hz' : (23:ℚ) ≤ p := by exact_mod_cast hz
      rw [ratio, div_le_div_iff₀ (by linarith : (0:ℚ)<p-1) (by norm_num)]
      linarith
  rw [← splitQ]
  refine (mul_le_mul_of_nonneg_left largeBound ?_).trans (small_bound s sub ⟨_,card⟩ budget)
  apply prod_nonneg
  intro p hp
  have hz := (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).two_le
  have hz' : (2:ℚ) ≤ p := by exact_mod_cast hz
  exact div_nonneg (by positivity) (by linarith)

theorem sigmaPrimorialBound {k : ℕ} (hk : 0 < k) (hmax : k ≤ 59772320) :
    55296 * (∑ d ∈ k.divisors, d) ≤ 323323 * k := by
  have h := (sigmaEulerBound hk.ne').trans (mul_le_mul_of_nonneg_left (ratioBound hk hmax) (by positivity))
  have hh : (55296:ℚ) * (↑(∑ d ∈ k.divisors, d) : ℚ) ≤ 323323 * k := by linarith
  exact_mod_cast hh
end AntisigmaSearch
