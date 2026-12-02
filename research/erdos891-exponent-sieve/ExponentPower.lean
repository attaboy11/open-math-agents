import Mathlib

/-! Restrictions on the exponents of a smooth number with prime predecessor. -/

namespace SevenWindow

/-- The predecessor of a proper power with base at least three has the proper divisor `x-1`. -/
theorem not_prime_pow_sub_one {x k : ℕ} (hx : 3 ≤ x) (hk : 2 ≤ k) :
    ¬ (x ^ k - 1).Prime := by
  intro hp
  have hlt : x < x ^ k := by
    simpa using (Nat.pow_lt_pow_right (a := x) (by omega) (show 1 < k by omega))
  rcases hp.eq_one_or_self_of_dvd (x - 1) (Nat.sub_one_dvd_pow_sub_one x k) with h | h <;> omega

/-- For positive exponents, a prime predecessor of `2^a * 3^b` forces `gcd a b = 1`. -/
theorem coprime_of_prime_pred_smooth {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hp : (2 ^ a * 3 ^ b - 1).Prime) : a.Coprime b := by
  apply Nat.coprime_iff_gcd_eq_one.mpr
  by_contra hne
  let g := a.gcd b
  have hg : 2 ≤ g := by
    have hpos := Nat.gcd_pos_of_pos_left b ha
    dsimp [g]
    omega
  obtain ⟨i, hi⟩ := Nat.gcd_dvd_left a b
  obtain ⟨j, hj⟩ := Nat.gcd_dvd_right a b
  have hjpos : 0 < j := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, mul_zero] at hj
    omega
  have hx : 3 ≤ 2 ^ i * 3 ^ j := by
    calc
      3 = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ j := Nat.pow_le_pow_right (by decide) hjpos
      _ ≤ 2 ^ i * 3 ^ j := Nat.le_mul_of_pos_left _ (by positivity)
  have hpow : (2 ^ i * 3 ^ j) ^ g = 2 ^ a * 3 ^ b := by
    rw [mul_pow, ← pow_mul, ← pow_mul]
    exact congrArg₂ (· * ·)
      (congrArg ((2 : ℕ) ^ ·) ((Nat.mul_comm i g).trans hi.symm))
      (congrArg ((3 : ℕ) ^ ·) ((Nat.mul_comm j g).trans hj.symm))
  exact not_prime_pow_sub_one hx hg (by rwa [hpow])

end SevenWindow
