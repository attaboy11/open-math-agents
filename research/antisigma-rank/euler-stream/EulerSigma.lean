import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic

/-! A finite Lambert-series identity in a commutative ring, evaluated at a nilpotent.
It computes the logarithmic derivative of the finite Euler product without division. -/

namespace AntisigmaEuler

open Finset

variable {R : Type*} [CommRing R]

private theorem powers_at_multiples (N d : ℕ) (hd : 0 < d) (x : R) (hx : x ^ (N+1) = 0) :
    (∑ j ∈ range N, x ^ (d * (j+1))) = ∑ n ∈ Icc 1 N, if d ∣ n then x ^ n else 0 := by
  apply sum_bij_ne_zero (fun j _ _ => d * (j+1))
  · intro j _ h
    refine mem_Icc.mpr ⟨Nat.mul_pos hd (by omega), ?_⟩
    by_contra! hlarge
    exact h (pow_eq_zero_of_le (by omega) hx)
  · intro j _ _ k _ _ eq
    have e := Nat.eq_of_mul_eq_mul_left hd eq
    omega
  · intro n hn h
    by_cases hv : d ∣ n
    · obtain ⟨j, rfl⟩ := hv
      cases j with
      | zero => simp at hn
      | succ j =>
        have hj : j + 1 ≤ d * (j+1) := Nat.le_mul_of_pos_left _ hd
        refine ⟨j, mem_range.mpr (by have := (mem_Icc.mp hn).2; omega), ?_, rfl⟩
        simpa using h
    · simp [hv] at h
  · simp

private theorem mul_tail_geom (N d : ℕ) (hd : 0 < d) (x : R) (hx : x ^ (N+1) = 0) :
    (1-x^d) * (∑ j ∈ range N, x ^ (d * (j+1))) = x^d := by
  let y := x ^ d
  have hz : y ^ (N+1) = 0 := by
    change (x ^ d) ^ (N+1) = 0
    rw [← pow_mul]
    exact pow_eq_zero_of_le (Nat.le_mul_of_pos_left _ hd) hx
  change (1-y) * _ = y
  simp_rw [pow_mul, pow_succ]
  change (1-y) * (∑ j ∈ range N, y^j * y) = y
  rw [← Finset.sum_mul]
  calc
    (1-y) * ((∑ j ∈ range N, y^j) * y) = ((∑ j ∈ range N, y^j) * (1-y)) * y := by ring
    _ = (1 - y^N) * y := by rw [geom_sum_mul_neg]
    _ = y := by linear_combination -hz

theorem sigma_sum_eq_lambert (N : ℕ) (x : R) (hx : x ^ (N+1) = 0) :
    (∑ n ∈ Icc 1 N, (ArithmeticFunction.sigma 1 n : R) * x ^ n) =
      ∑ d ∈ Icc 1 N, (d : R) * ∑ j ∈ range N, x ^ (d * (j+1)) := by
  classical
  calc
    _ = ∑ n ∈ Icc 1 N, ∑ d ∈ Icc 1 N, (d : R) * (if d ∣ n then x ^ n else 0) := by
      apply sum_congr rfl
      intro n hn
      have hnpos := (mem_Icc.mp hn).1
      have hset : (Icc 1 N).filter (· ∣ n) = n.divisors := by
        ext d
        simp only [mem_filter,mem_Icc,Nat.mem_divisors]
        constructor
        · rintro ⟨_, hd⟩
          exact ⟨hd, by omega⟩
        · rintro ⟨hd, hne⟩
          exact ⟨⟨Nat.pos_of_mem_divisors (Nat.mem_divisors.mpr ⟨hd,hne⟩),
             (Nat.le_of_dvd hnpos hd).trans (mem_Icc.mp hn).2⟩, hd⟩
      rw [ArithmeticFunction.sigma_one_apply, Nat.cast_sum, Finset.sum_mul, ← hset, Finset.sum_filter]
      apply sum_congr rfl
      intro d _
      split <;> simp_all
    _ = _ := by
      rw [Finset.sum_comm]
      apply sum_congr rfl
      intro d hd
      rw [powers_at_multiples N d (mem_Icc.mp hd).1 x hx, Finset.mul_sum]

/-- The product times the sum-of-divisors series equals minus its logarithmic
derivative multiplied by the variable. All indices above the cutoff vanish. -/
theorem product_mul_sigma (N : ℕ) (x : R) (hx : x ^ (N+1) = 0) :
    (∏ j ∈ Icc 1 N, (1 - x^j)) *
        (∑ n ∈ Icc 1 N, (ArithmeticFunction.sigma 1 n : R) * x^n) =
      ∑ d ∈ Icc 1 N, (d:R) * x^d * ∏ j ∈ (Icc 1 N).erase d, (1 - x^j) := by
  classical
  rw [sigma_sum_eq_lambert N x hx, Finset.mul_sum]
  apply sum_congr rfl
  intro d hd
  rw [← Finset.prod_erase_mul _ _ hd]
  have h := mul_tail_geom N d (mem_Icc.mp hd).1 x hx
  linear_combination ((d:R) * ∏ j ∈ (Icc 1 N).erase d, (1-x^j)) * h
end AntisigmaEuler
