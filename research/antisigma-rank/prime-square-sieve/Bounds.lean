import Neighbors

/-! Exact divisor support restrictions for the larger endpoint of an antisigma collision.
The prime partition follows the Euler-product bound in AntisigmaSearch.sigmaEulerBound.
The extra bounds condition that finite partition on a missing prime. -/
namespace AntisigmaSearch.Pruning
open Finset
private def rho (p : ℕ) : ℚ := (p:ℚ) / (p-1)
private def small : Finset ℕ := {2,3,5,7,11,13,17,19}
private def ceiling (q : ℕ) : ℕ := if q=2 then 293 else if q=3 then 390 else 490

private theorem finite_bound : ∀ s ∈ small.powerset, ∀ e : Fin 6,
    (∏ p ∈ s, p)*23^e.val ≤ 59772320 →
    ∀ q ∈ ({2,3,5}:Finset ℕ), q ∉ s →
    (∏ p ∈ s, rho p) * (23/22 : ℚ)^e.val ≤ ceiling q/100 := by
  decide +kernel

private theorem missing_bound {k q : ℕ} (hk : 0 < k) (hmax : k ≤ 59772320)
    (qp : q ∈ ({2,3,5}:Finset ℕ)) (missing : ¬q ∣ k) :
    100 * (∑ d ∈ k.divisors, d) ≤ ceiling q * k := by
  let s := k.primeFactors.filter (fun p => p < 23)
  let t := k.primeFactors.filter (fun p => ¬ p < 23)
  have splitN : (∏ p ∈ s, p) * (∏ p ∈ t, p) = ∏ p ∈ k.primeFactors, p :=
    prod_filter_mul_prod_filter_not k.primeFactors (· < 23) id
  have splitQ : (∏ p ∈ s, rho p) * (∏ p ∈ t, rho p) =
      ∏ p ∈ k.primeFactors, rho p :=
    prod_filter_mul_prod_filter_not k.primeFactors (· < 23) rho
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
  have sub : s ∈ small.powerset := by
    apply mem_powerset.mpr
    intro p hp
    have prime : p.Prime := Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
    have bound : p < 23 := (mem_filter.mp hp).2
    interval_cases p <;> norm_num [small] at *
  have largeBound : (∏ p ∈ t, rho p) ≤ (23/22 : ℚ)^t.card := by
    rw [← prod_const]
    apply prod_le_prod
    · intro p hp
      have hz := (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).two_le
      have hz' : (2:ℚ) ≤ p := by exact_mod_cast hz
      exact div_nonneg (by positivity) (by linarith)
    · intro p hp
      have hz : 23 ≤ p := by have := (mem_filter.mp hp).2; omega
      have hz' : (23:ℚ) ≤ p := by exact_mod_cast hz
      rw [rho, div_le_div_iff₀ (by linarith : (0:ℚ)<p-1) (by norm_num)]
      linarith

  have hmissing : q ∉ s := fun H => missing (Nat.dvd_of_mem_primeFactors (mem_filter.mp H).1)
  have hpos : 0 ≤ ∏ p ∈ s, rho p := by
    apply prod_nonneg
    intro p hp
    have hz := (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).two_le
    have hz' : (2:ℚ) ≤ p := by exact_mod_cast hz
    exact div_nonneg (by positivity) (by linarith)
  have hratio : (∏ p ∈ k.primeFactors, rho p) ≤ ceiling q / 100 := by
    rw [← splitQ]
    exact (mul_le_mul_of_nonneg_left largeBound hpos).trans
      (finite_bound s sub ⟨_,card⟩ budget q qp hmissing)
  have hs := AntisigmaSearch.sigmaEulerBound hk.ne'
  change (↑(∑ d ∈ k.divisors, d) : ℚ) ≤ (k:ℚ) * ∏ p ∈ k.primeFactors, rho p at hs
  have ht := hs.trans (mul_le_mul_of_nonneg_left hratio (by positivity))
  have h : (100:ℚ)*(↑(∑ d ∈ k.divisors, d):ℚ) ≤ ceiling q*k := by linarith
  exact_mod_cast h

theorem sigma_without_two {k : ℕ} (hk : 0 < k) (hmax : k ≤ 59772320) (absent : ¬2 ∣ k) :
    100 * ArithmeticFunction.sigma 1 k ≤ 293 * k := by
  simpa [ArithmeticFunction.sigma_one_apply, ceiling] using
    (missing_bound hk hmax (q := 2) (by decide) absent)

theorem sigma_without_three {k : ℕ} (hk : 0 < k) (hmax : k ≤ 59772320) (absent : ¬3 ∣ k) :
    100 * ArithmeticFunction.sigma 1 k ≤ 390 * k := by
  simpa [ArithmeticFunction.sigma_one_apply, ceiling] using
    (missing_bound hk hmax (q := 3) (by decide) absent)

theorem sigma_without_five {k : ℕ} (hk : 0 < k) (hmax : k ≤ 59772320) (absent : ¬5 ∣ k) :
    100 * ArithmeticFunction.sigma 1 k ≤ 490 * k := by
  simpa [ArithmeticFunction.sigma_one_apply, ceiling] using
    (missing_bound hk hmax (q := 5) (by decide) absent)

end AntisigmaSearch.Pruning
