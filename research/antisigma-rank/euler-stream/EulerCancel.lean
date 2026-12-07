import EulerSigma
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Data.ZMod.Basic

namespace AntisigmaEuler
open Finset

variable {R : Type*} [CommRing R]

theorem product_isUnit (N : ℕ) (x : R) (hx : x ^ (N+1) = 0) :
    IsUnit (∏ j ∈ Icc 1 N, (1-x^j)) := by
  apply Finset.prod_induction
  · intro a b ha hb
    exact ha.mul hb
  · exact isUnit_one
  · intro j hj
    apply IsNilpotent.isUnit_one_sub
    refine ⟨N+1, ?_⟩
    rw [← pow_mul]
    exact pow_eq_zero_of_le (Nat.le_mul_of_pos_left _ (mem_Icc.mp hj).1) hx

/-- A single multiplication and equality in a finite ring authenticates a proposed
evaluation of the whole sum of divisors series, since the Euler product is invertible. -/
theorem certify_sigma (N : ℕ) (x candidate : R) (hx : x ^ (N+1) = 0)
    (certificate : (∏ j ∈ Icc 1 N, (1 - x^j)) * candidate =
      ∑ d ∈ Icc 1 N, (d:R) * x^d * ∏ j ∈ (Icc 1 N).erase d, (1 - x^j)) :
    candidate = ∑ n ∈ Icc 1 N, (ArithmeticFunction.sigma 1 n : R) * x^n :=
  (product_isUnit N x hx).mul_right_inj.mp (certificate.trans (product_mul_sigma N x hx).symm)

theorem radix_nilpotent (b N : ℕ) : (b : ZMod (b^(N+1)))^(N+1) = 0 := by
  rw [← Nat.cast_pow]
  exact ZMod.natCast_self _

end AntisigmaEuler
