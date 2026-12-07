import SparseCoefficients
import TreeCorrect

/-! Exact evaluation of the packed denominator and negative Euler derivative. -/
namespace PackedAntisigma
open Finset

private theorem parity_eq (k : ℕ) : paritySign k = (-1:ℤ)^k := by
  unfold paritySign
  by_cases h : k%2=0
  · rw [if_pos h, (Nat.even_iff.mpr h).neg_one_pow]
  · have h' : Odd k := Nat.odd_iff.mpr (by omega)
    rw [if_neg h,h'.neg_one_pow]

private theorem region_eq (h : ℕ) : Ico 1 (1+2^h) = Icc 1 (2^h) := by
  ext k
  simp only [mem_Ico,mem_Icc]
  omega

private theorem deriv_weight (N i : ℕ) :
    truncWeight N (fun d => -(d:ℤ)*(B:ℤ)^d) i = -(i:ℤ)*boundedPower N i := by
  by_cases h : i≤N <;> simp [truncWeight,boundedPower,h]

/-- Euler's denominator and its negative Euler derivative evaluated at B, truncated at N. -/
theorem tree_coefficients (N h : ℕ) (hk : N < pm (2^h+1)) :
    (1 + jetValue (tree N 1 h) 1 =
      ∑ i ∈ range (N+1), (PowerSeries.pentagonalSeries ℤ).coeff i * (B:ℤ)^i) ∧
    (jetDerivative (tree N 1 h) 1 =
      ∑ i ∈ range (N+1), (PowerSeries.pentagonalSeries ℤ).coeff i * (-(i:ℤ)*(B:ℤ)^i)) := by
  have t := tree_values N 1 h
  rw [show pm 1 = 1 by decide, region_eq] at t
  have a := sparse_coefficients N (2^h) hk (fun i => (B:ℤ)^i)
  have b := sparse_coefficients N (2^h) hk (fun i => -(i:ℤ)*(B:ℤ)^i)
  constructor
  · rw [t.1,a]
    simp only [pow_zero]
    congr 1
    apply sum_congr rfl
    intro i hi
    simp [eulerTerm,parity_eq,boundedPower,truncWeight]
  · rw [t.2,b]
    simp only [Nat.cast_zero,neg_zero,zero_mul,zero_add]
    apply sum_congr rfl
    intro i hi
    simp only [derivTerm,parity_eq,deriv_weight]
    ring

#print axioms tree_coefficients
end PackedAntisigma
