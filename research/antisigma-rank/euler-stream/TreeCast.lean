import Aggregate

namespace PackedAntisigma
open Finset

theorem tree_coefficients_cast (R : Type*) [CommRing R] (N h : ℕ) (hk : N < pm (2^h+1)) :
    (((1 + jetValue (tree N 1 h) 1 : ℤ) : R) =
      ∑ i ∈ range (N+1), ((PowerSeries.pentagonalSeries ℤ).coeff i : R) * (B:R)^i) ∧
    ((jetDerivative (tree N 1 h) 1 : R) =
      -∑ i ∈ range (N+1), (i:R) * ((PowerSeries.pentagonalSeries ℤ).coeff i : R) * (B:R)^i) := by
  obtain ⟨den, num⟩ := tree_coefficients N h hk
  constructor
  · rw [den]
    push_cast
    rfl
  · rw [num, ← sum_neg_distrib]
    push_cast
    apply sum_congr rfl
    intro i hi
    ring

#print axioms tree_coefficients_cast
end PackedAntisigma
