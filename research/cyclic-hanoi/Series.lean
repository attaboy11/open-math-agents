import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic

/-! Coefficient identities for Paul Zimmermann's recurrence and Stefano Spezia's
generating function for the one-step cyclic Tower of Hanoi, OEIS A338024. -/
namespace CyclicHanoi
open PowerSeries

def initial (n : ℕ) : ℤ :=
  [0, 1, 6, 15, 28, 57, 98, 179, 304, 521, 894, 1519].getD n 0

noncomputable def denominator : PowerSeries ℤ := (1 - X) * (1 + X) * (1 - X - 2 * X ^ 3)

noncomputable def numerator : PowerSeries ℤ :=
  X * (1 + 5 * X + 8 * X ^ 2 + 6 * X ^ 3 + 8 * X ^ 4 + 8 * X ^ 6 -
    4 * X ^ 8 + 4 * X ^ 9 - 4 * X ^ 10)

private theorem lhs_coeff (f : ℕ → ℤ) (n : ℕ) :
    coeff n (mk f * denominator) =
      f n - (if 1 ≤ n then f (n-1) else 0) - (if 2 ≤ n then f (n-2) else 0) -
      (if 3 ≤ n then f (n-3) else 0) + 2 * (if 5 ≤ n then f (n-5) else 0) := by
  let A := mk f
  have expand : A * denominator =
      A - A * X ^ 1 - A * X ^ 2 - A * X ^ 3 + (A * X ^ 5 + A * X ^ 5) := by
    unfold denominator
    ring
  change coeff n (A * denominator) = _
  rw [expand]
  simp only [map_add, map_sub, coeff_mul_X_pow', A, coeff_mk]
  ring

private theorem rhs_coeff (n : ℕ) :
    coeff n numerator =
      (if n=1 then 1 else 0) + (if n=2 then 5 else 0) + (if n=3 then 8 else 0) +
      (if n=4 then 6 else 0) + (if n=5 then 8 else 0) + (if n=7 then 8 else 0) -
      (if n=9 then 4 else 0) + (if n=10 then 4 else 0) - (if n=11 then 4 else 0) := by
  have expand : numerator = X ^ 1 + (5 : ℕ) • X ^ 2 + (8 : ℕ) • X ^ 3 +
      (6 : ℕ) • X ^ 4 + (8 : ℕ) • X ^ 5 + (8 : ℕ) • X ^ 7 - (4 : ℕ) • X ^ 9 +
      (4 : ℕ) • X ^ 10 - (4 : ℕ) • X ^ 11 := by
    unfold numerator
    simp only [nsmul_eq_mul]
    ring
  rw [expand]
  simp only [map_add, map_sub, map_nsmul, coeff_X_pow]
  simp only [nsmul_eq_mul, mul_ite, mul_one, mul_zero]
  norm_num

theorem recurrence_and_initial_imply_series (f : ℕ → ℤ)
    (base : ∀ n < 12, f n = initial n)
    (tail : ∀ n > 11, f n = f (n-1) + f (n-2) + f (n-3) - 2 * f (n-5)) :
    mk f * denominator = numerator := by
  apply PowerSeries.ext
  intro n
  rw [lhs_coeff, rhs_coeff]
  by_cases h : n < 12
  · interval_cases n <;> norm_num [base, initial, List.getD]
  · have ht := tail n (by omega)
    simp (disch := omega) only [if_pos, if_neg]
    linarith

theorem series_implies_recurrence (f : ℕ → ℤ) (series : mk f * denominator = numerator)
    (n : ℕ) (hn : n > 11) : f n = f (n-1) + f (n-2) + f (n-3) - 2 * f (n-5) := by
  have eqn := congrArg (coeff n) series
  rw [lhs_coeff, rhs_coeff] at eqn
  simp (disch := omega) only [if_pos, if_neg] at eqn
  linarith

/-- The generating function fixes every base case as well as the whole recurrence. -/
theorem series_iff (f : ℕ → ℤ) : mk f * denominator = numerator ↔
    (∀ n < 12, f n = initial n) ∧
    (∀ n > 11, f n = f (n-1) + f (n-2) + f (n-3) - 2 * f (n-5)) := by
  constructor
  · intro formula
    refine ⟨?_, series_implies_recurrence f formula⟩
    have small_coeff (n : ℕ) (h : n < 12) :
        coeff n (mk initial * denominator) = coeff n numerator := by
      rw [lhs_coeff, rhs_coeff]
      interval_cases n <;> norm_num [initial, List.getD]
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      have same := (congrArg (coeff n) formula).trans (small_coeff n hn).symm
      rw [lhs_coeff, lhs_coeff] at same
      have shift (d : ℕ) (hd : 0 < d) :
          (if d ≤ n then f (n-d) else 0) = (if d ≤ n then initial (n-d) else 0) := by
        split_ifs with he
        · exact ih _ (by omega) (by omega)
        · rfl
      rw [shift 1 (by decide), shift 2 (by decide), shift 3 (by decide),
        shift 5 (by decide)] at same
      linarith
  · rintro ⟨base, tail⟩
    exact recurrence_and_initial_imply_series f base tail

#print axioms series_iff
end CyclicHanoi
