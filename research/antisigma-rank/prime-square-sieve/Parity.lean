import Support
namespace AntisigmaSearch.Pruning
open Finset ArithmeticFunction OMA.S_oeis_a231364

/-- An integer whose odd part is square. -/
def squareOrDouble (n : ℕ) : Prop := ∃ t : ℕ, n=t^2 ∨ n=2*t^2

private theorem shape_mul {a b : ℕ} (h : squareOrDouble a) (g : squareOrDouble b) :
    squareOrDouble (a*b) := by
  rcases h with ⟨x,h | h⟩ <;> rcases g with ⟨y,g | g⟩ <;> subst a <;> subst b
  · exact ⟨x*y,Or.inl (by ring)⟩
  · exact ⟨x*y,Or.inr (by ring)⟩
  · exact ⟨x*y,Or.inr (by ring)⟩
  · exact ⟨2*x*y,Or.inl (by ring)⟩

theorem shape_of_odd_sigma (n : ℕ) (h : Odd (sigma 1 n)) : squareOrDouble n := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => exact ⟨0,Or.inl rfl⟩
  | prime_pow p e prime =>
    by_cases even : Even e
    · rcases even with ⟨u,rfl⟩
      exact ⟨p^u,Or.inl (by rw [pow_add]; ring)⟩
    · obtain ⟨u,he⟩ := Nat.not_even_iff_odd.mp even
      by_cases two : p=2
      · subst p
        exact ⟨2^u,Or.inr (by rw [he]; ring)⟩
      · have op := (prime.eq_two_or_odd.resolve_left two)
        rw [sigma_one_apply_prime_pow prime,Finset.odd_sum_iff_odd_card_odd] at h
        have allodd (i : ℕ) : Odd (p^i) := (Nat.odd_iff.mpr op).pow
        simp [allodd] at h
        rw [Nat.odd_iff] at h
        omega
  | coprime a b _ _ co ia ib =>
    rw [isMultiplicative_sigma.map_mul_of_coprime co] at h
    exact shape_mul (ia (Nat.odd_mul.mp h).1) (ib (Nat.odd_mul.mp h).2)

/-- A distance-two collision must meet a square or twice a square. -/
theorem gap_two_square_endpoint {n : ℕ} (hn : 0 < n)
    (hit : antisigma (n+2) = antisigma n) : squareOrDouble n ∨ squareOrDouble (n+2) := by
  have h := AntisigmaCensus.ant_sigma hn
  have j := AntisigmaCensus.ant_sigma (n := n+2) (by omega)
  rw [hit] at j
  have poly : (n+2+1)*(n+2) = (n+1)*n+4*n+6 := by ring
  by_cases odd : Odd (sigma 1 n)
  · exact Or.inl (shape_of_odd_sigma _ odd)
  · apply Or.inr
    apply shape_of_odd_sigma
    rw [Nat.odd_iff] at *
    omega
theorem gap_one_square_endpoint {n : ℕ} (hn : 0 < n) (odd_high : Odd (n+1))
    (hit : antisigma (n+1) = antisigma n) : squareOrDouble n ∨ squareOrDouble (n+1) := by
  rw [Nat.odd_iff] at odd_high
  have h := AntisigmaCensus.ant_sigma hn
  have j := AntisigmaCensus.ant_sigma (n := n+1) (by omega)
  rw [hit] at j
  have poly : (n+1+1)*(n+1) = (n+1)*n+2*n+2 := by ring
  by_cases odd : Odd (sigma 1 n)
  · exact Or.inl (shape_of_odd_sigma _ odd)
  · apply Or.inr
    apply shape_of_odd_sigma
    rw [Nat.odd_iff] at *
    omega

theorem gap_three_square_endpoint {n : ℕ} (hn : 0 < n) (bound : n ≤ 29886160)
    (hit : antisigma (n+3) = antisigma n) : squareOrDouble n ∨ squareOrDouble (n+3) := by
  have six := (upper_support hn bound hit).2.1 (by omega)
  have h := AntisigmaCensus.ant_sigma hn
  have j := AntisigmaCensus.ant_sigma (n := n+3) (by omega)
  rw [hit] at j
  have poly : (n+3+1)*(n+3) = (n+1)*n+6*n+12 := by ring
  by_cases odd : Odd (sigma 1 n)
  · exact Or.inl (shape_of_odd_sigma _ odd)
  · apply Or.inr
    apply shape_of_odd_sigma
    rw [Nat.odd_iff] at *
    omega

end AntisigmaSearch.Pruning
#print axioms AntisigmaSearch.Pruning.gap_two_square_endpoint
#print axioms AntisigmaSearch.Pruning.gap_one_square_endpoint
#print axioms AntisigmaSearch.Pruning.gap_three_square_endpoint
