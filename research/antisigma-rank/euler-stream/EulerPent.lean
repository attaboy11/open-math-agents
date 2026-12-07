import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic

namespace PackedEuler
open Finset Filter

noncomputable def eulerPolynomial (N : ℕ) : Polynomial ℤ :=
  ∏ j∈range N, (1-Polynomial.X^(j+1))
noncomputable def finiteProduct (R : Type*) [CommRing R] (N : ℕ) : PowerSeries R :=
  ∏ j∈range N, (1-PowerSeries.X^(j+1))

theorem coeff_step (R : Type*) [CommRing R] {N i : ℕ} (hi : i≤N) :
    (finiteProduct R (N+1)).coeff i = (finiteProduct R N).coeff i := by
  rw [finiteProduct,prod_range_succ,mul_sub,mul_one,map_sub,PowerSeries.coeff_mul_X_pow']
  rw [if_neg (by omega)]
  simp [finiteProduct]

theorem coeff_stable (R : Type*) [CommRing R] (i : ℕ) {N M : ℕ} (hi : i≤N) (hm : N≤M) :
    (finiteProduct R M).coeff i = (finiteProduct R N).coeff i := by
  induction M,hm using Nat.le_induction with
  | base => rfl
  | succ k hk ih => exact (coeff_step R (by omega)).trans ih

theorem coeff_finite_eq (R : Type*) [CommRing R] {N i : ℕ} (hi : i≤N) :
    (finiteProduct R N).coeff i = (PowerSeries.pentagonalSeries R).coeff i := by
  have H := Filter.tendsto_finset_range.eventually (PowerSeries.coeff_prod_one_sub_X_pow_eventually_eq R i)
  obtain ⟨k,hk⟩ := Filter.eventually_atTop.mp H
  have eq := hk (max N k) (le_max_right _ _)
  exact (coeff_stable R i hi (le_max_left N k)).symm.trans eq

theorem poly_coeff {N i : ℕ} (hi : i≤N) :
    (eulerPolynomial N).coeff i = (PowerSeries.pentagonalSeries ℤ).coeff i := by
  rw [← coeff_finite_eq ℤ hi]
  have h : ((eulerPolynomial N):PowerSeries ℤ) = finiteProduct ℤ N := by
    change Polynomial.coeToPowerSeries.ringHom (∏ j∈range N,(1-Polynomial.X^(j+1):Polynomial ℤ)) = _
    rw [map_prod]
    simp [finiteProduct]
  rw [← h,Polynomial.coeff_coe]

#print axioms coeff_finite_eq
#print axioms poly_coeff
end PackedEuler
