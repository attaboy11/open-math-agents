import Mathlib

/-! A factorization witness certifies a divisor sum without enumerating every integer below the input. -/
namespace AntisigmaSearch

def factorSigma (l : List ℕ) : ℕ :=
  ∏ p ∈ l.toFinset, ∑ i ∈ Finset.range (l.count p + 1), p ^ i

theorem sigmaOfFactors {n : ℕ} {l : List ℕ} (hn : 0 < n) (hp : l.prod = n)
    (pr : ∀ p ∈ l, Nat.Prime p) : (∑ d ∈ n.divisors, d) = factorSigma l := by
  have perm := Nat.primeFactorsList_unique hp pr
  have hset : l.toFinset = n.primeFactors := List.toFinset_eq_of_perm _ _ perm
  rw [← ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn.ne']
  simp only [mul_one, factorSigma, hset]
  apply Finset.prod_congr rfl
  intro p pp
  rw [perm.count_eq p, Nat.primeFactorsList_count_eq]

end AntisigmaSearch
