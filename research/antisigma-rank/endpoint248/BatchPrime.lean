import PrimeGcd
/-! Positive factorization witnesses can share a single modular-inverse certificate per range. -/
namespace AntisigmaSearch
theorem coprime_of_inverse {a b w : ℕ} (h : (a*w)%b=1) : Nat.Coprime a b := by
  let g := Nat.gcd a b
  have hga : g ∣ a := Nat.gcd_dvd_left _ _
  have hgb : g ∣ b := Nat.gcd_dvd_right _ _
  have hd : g ∣ (a*w)%b := (Nat.dvd_mod_iff hgb).2 (dvd_mul_of_dvd_left hga _)
  rw [h] at hd
  exact Nat.dvd_one.mp hd

theorem prime_of_product {p r t : ℕ} (hp : 2 ≤ p) (hb : p < (r+1)^2)
    (ht : Nat.Coprime r.factorial t) (hd : p ∣ t) : p.Prime :=
  prime_of_gcd_factorial hp hb (Nat.Coprime.coprime_dvd_left hd ht.symm)

structure FactorBuckets where
  small : ℕ
  mid : ℕ
  big : ℕ

def FactorBuckets.recognizes (s : FactorBuckets) (p : ℕ) : Bool :=
  if p ≤ 9 then p==2 || p==3 || p==5 || p==7
  else if p ≤ 81 then s.small % p == 0
  else if p ≤ 5625 then s.mid % p == 0
  else decide (p ≤ 30250000) && s.big % p == 0

theorem FactorBuckets.sound {s : FactorBuckets}
    (h₉ : Nat.Coprime (Nat.factorial 9) s.small)
    (h₇₅ : Nat.Coprime (Nat.factorial 75) s.mid)
    (h₅₅₀₀ : Nat.Coprime (Nat.factorial 5500) s.big)
    {p : ℕ} (h : s.recognizes p = true) : Nat.Prime p := by
  unfold recognizes at h
  split at h
  · simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with ((rfl | rfl) | rfl) | rfl <;> decide
  split at h
  · exact prime_of_product (by omega) (by omega) h₉ ((Nat.dvd_iff_mod_eq_zero).2 (by simpa using h))
  split at h
  · exact prime_of_product (by omega) (by omega) h₇₅ ((Nat.dvd_iff_mod_eq_zero).2 (by simpa using h))
  · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    exact prime_of_product (by omega) (by omega) h₅₅₀₀ ((Nat.dvd_iff_mod_eq_zero).2 h.2)
end AntisigmaSearch
