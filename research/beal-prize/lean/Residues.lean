import Mersenne

namespace BealMersenne

/-- The three nonidentity invertible residues modulo eight. -/
def nonidentityUnit (a : ℕ) : Prop := a % 8 = 3 ∨ a % 8 = 5 ∨ a % 8 = 7

private theorem unit_square {a : ℕ} (ha : nonidentityUnit a) : a^2 % 8 = 1 := by
  rw [Nat.pow_mod]
  rcases ha with h | h | h <;> rw [h]

private theorem even_exp {a n : ℕ} (ha : nonidentityUnit a) (hn : Even n) :
    a^n % 8 = 1 := by
  obtain ⟨m, hm⟩ := hn
  rw [show n = 2*m by omega, pow_mul, Nat.pow_mod (a^2) m 8, unit_square ha]
  simp

private theorem odd_exp {a n : ℕ} (ha : nonidentityUnit a) (hn : Odd n) :
    a^n % 8 = a % 8 := by
  obtain ⟨m, hm⟩ := hn
  rw [hm, pow_succ, Nat.mul_mod]
  have h : Even (2*m) := ⟨m, by omega⟩
  rw [even_exp ha h, one_mul, Nat.mod_mod]

theorem even_exponents_of_distinct_units {a b x y z : ℕ} (hx : 3 ≤ x)
    (ha : nonidentityUnit a) (hb : nonidentityUnit b) (hab : a % 8 ≠ b % 8)
    (heq : 2^x + a^y = b^z) : Even y ∧ Even z := by
  have hz : 8 ∣ 2^x := Nat.pow_dvd_pow 2 hx
  have h := congrArg (fun n : ℕ => n % 8) heq
  simp only [Nat.add_mod, Nat.mod_eq_zero_of_dvd hz, zero_add, Nat.mod_mod] at h
  rcases Nat.even_or_odd y with ey | oy <;> rcases Nat.even_or_odd z with ez | oz
  · exact ⟨ey,ez⟩
  · rw [even_exp ha ey, odd_exp hb oz] at h
    unfold nonidentityUnit at hb
    omega
  · rw [odd_exp ha oy, even_exp hb ez] at h
    unfold nonidentityUnit at ha
    omega
  · exact False.elim (hab ((odd_exp ha oy).symm.trans (h.trans (odd_exp hb oz))))

/-- Distinct nonidentity unit classes for the two odd bases exclude every exponent triple. -/
theorem no_distinct_nonidentity_units {b c x y z : ℕ} (hx : 3 ≤ x) (hy : 3 ≤ y)
    (hb : nonidentityUnit b) (hc : nonidentityUnit c) (hne : b % 8 ≠ c % 8) :
    2^x + b^y ≠ c^z := by
  intro heq
  obtain ⟨ey, ez⟩ := even_exponents_of_distinct_units hx hb hc hne heq
  unfold nonidentityUnit at hb
  have hf : 4 ≤ y := by obtain ⟨k,hk⟩ := ey; omega
  exact no_even_exponent_pair (by omega) (Nat.odd_iff.mpr (by omega)) (by omega) hf ey ez heq

/-- The same residue exclusion holds for every power-of-two first base. -/
theorem no_distinct_units_pow_two_base {d b c x y z : ℕ} (hdx : 3 ≤ d*x) (hy : 3 ≤ y)
    (hb : nonidentityUnit b) (hc : nonidentityUnit c) (hne : b % 8 ≠ c % 8) :
    (2^d)^x + b^y ≠ c^z := by
  rw [← pow_mul]
  exact no_distinct_nonidentity_units hdx hy hb hc hne

end BealMersenne
