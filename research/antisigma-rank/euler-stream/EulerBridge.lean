import EulerCancel
import EulerPent

namespace PackedEuler
open Finset Polynomial
variable {R : Type*} [CommRing R]

/-- Evaluation at a nilpotent is exact after truncation at the nilpotence bound. -/
theorem eval_trunc (p : ℤ[X]) (N : ℕ) (x : R) (hx : x^(N+1)=0) :
    p.eval₂ (Int.castRingHom R) x = ∑ i ∈ range (N+1), (p.coeff i : R)*x^i := by
  rw [eval₂_eq_sum, Polynomial.sum_def]
  refine Finset.sum_bij_ne_zero (fun i _ _ => i) ?_ (by simp) ?_ (by simp)
  · intro i _ hi
    by_contra! h
    have h' : N+1 ≤ i := by simpa using h
    exact hi (by simp [pow_eq_zero_of_le h' hx])
  · intro i hi h
    refine ⟨i, ?_, h, rfl⟩
    rw [Polynomial.mem_support_iff]
    intro hz
    simp [hz] at h

theorem euler_Icc (N : ℕ) :
    eulerPolynomial N = ∏ j ∈ Icc 1 N, (1-X^j : ℤ[X]) := by
  rw [← Ico_add_one_right_eq_Icc, Finset.prod_Ico_eq_prod_range]
  simp [eulerPolynomial, Nat.add_comm]

theorem product_eq_pentagonal (N : ℕ) (x : R) (hx : x^(N+1) = 0) :
    ∏ j ∈ Icc 1 N, (1-x^j) =
      ∑ i ∈ range (N+1), ((PowerSeries.pentagonalSeries ℤ).coeff i:R)*x^i := by
  calc
    _ = (eulerPolynomial N).eval₂ (Int.castRingHom R) x := by
      rw [euler_Icc, eval₂_finsetProd]
      simp
    _ = _ := by
      rw [eval_trunc _ _ _ hx]
      apply Finset.sum_congr rfl
      intro i hi
      rw [poly_coeff (Nat.lt_succ_iff.mp (mem_range.mp hi))]

theorem weighted_coeff (p : ℤ[X]) (i : ℕ) :
    (X * derivative p).coeff i = (i:ℤ)*p.coeff i := by
  cases i with
  | zero => simp
  | succ i => simp [coeff_X_mul, coeff_derivative, mul_comm]

theorem eval_weighted_eq_omitted_product (N : ℕ) (x : R) :
    -(X * derivative (eulerPolynomial N)).eval₂ (Int.castRingHom R) x =
      ∑ d ∈ Icc 1 N, (d:R)*x^d * ∏ j ∈ (Icc 1 N).erase d, (1-x^j) := by
  rw [euler_Icc, derivative_prod_finset, eval₂_mul, eval₂_X, eval₂_finsetSum,
    Finset.mul_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro d hd
  have hdpos : 1 ≤ d := (mem_Icc.mp hd).1
  cases d with
  | zero => omega
  | succ k =>
    rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow]
    simp [eval₂_finsetProd, pow_succ]
    ring

theorem omitted_product_eq_weighted_pentagonal (N : ℕ) (x : R) (hx : x^(N+1)=0) :
    (∑ d ∈ Icc 1 N, (d:R)*x^d * ∏ j ∈ (Icc 1 N).erase d, (1-x^j)) =
      -∑ i ∈ range (N+1), (i:R)*((PowerSeries.pentagonalSeries ℤ).coeff i:R)*x^i := by
  rw [← eval_weighted_eq_omitted_product, eval_trunc _ _ _ hx]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [weighted_coeff, poly_coeff (Nat.lt_succ_iff.mp (mem_range.mp hi))]
  push_cast
  rfl

theorem pentagonal_sigma_identity (N : ℕ) (x : R) (hx : x^(N+1)=0) :
    (∑ i ∈ range (N+1), ((PowerSeries.pentagonalSeries ℤ).coeff i:R)*x^i) *
      (∑ n ∈ Icc 1 N, (ArithmeticFunction.sigma 1 n:R)*x^n) =
      -∑ i ∈ range (N+1), (i:R)*((PowerSeries.pentagonalSeries ℤ).coeff i:R)*x^i := by
  rw [← product_eq_pentagonal _ _ hx, AntisigmaEuler.product_mul_sigma _ _ hx,
    omitted_product_eq_weighted_pentagonal _ _ hx]

theorem pentagonal_certify_sigma (N : ℕ) (x candidate : R) (hx : x^(N+1)=0)
    (h : (∑ i ∈ range (N+1), ((PowerSeries.pentagonalSeries ℤ).coeff i:R)*x^i) * candidate =
      -∑ i ∈ range (N+1), (i:R)*((PowerSeries.pentagonalSeries ℤ).coeff i:R)*x^i) :
    candidate = ∑ n ∈ Icc 1 N, (ArithmeticFunction.sigma 1 n:R)*x^n := by
  apply AntisigmaEuler.certify_sigma _ _ _ hx
  rw [product_eq_pentagonal _ _ hx, omitted_product_eq_weighted_pentagonal _ _ hx, h]

#print axioms pentagonal_sigma_identity
#print axioms pentagonal_certify_sigma
end PackedEuler
