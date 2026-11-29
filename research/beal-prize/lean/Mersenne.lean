import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

namespace BealMersenne

/-- An odd divisor of a power of two is one. -/
private theorem odd_divisor_two_pow {d k : ℕ} (hd : Odd d) (h : d ∣ 2^k) : d = 1 := by
  obtain ⟨s, _, hs⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp h
  cases s with
  | zero => simpa using hs
  | succ s =>
    rw [pow_succ] at hs
    obtain ⟨w, hw⟩ := hd
    omega

/-- For odd b, the cofactor of b+1 in b^(2m+1)+1 is odd. -/
private theorem odd_exponent_factor (b : ℕ) (hb : Odd b) (m : ℕ) :
    ∃ w : ℕ, b^(2*m+1)+1 = (b+1)*(2*w+1) := by
  obtain ⟨q, hq⟩ := hb
  induction m with
  | zero => exact ⟨0, by simp⟩
  | succ m ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨w + b^(2*m+1)*q, ?_⟩
    rw [show 2*(m+1)+1 = (2*m+1)+2 by omega, pow_add]
    have factor : b^2 = 1 + (b+1)*(2*q) := by rw [hq]; ring
    rw [factor]
    nlinarith only [hw]

/-- No proper power of an odd integer greater than one is one less than a power of two. -/
theorem no_odd_perfect_power_plus_one {b t k : ℕ} (hb : 1 < b) (ho : Odd b) (ht : 2 ≤ t) :
    b^t+1 ≠ 2^k := by
  intro heq
  have hlarge : b < b^t := by
    simpa using (Nat.pow_lt_pow_right hb (show 1 < t by omega))
  rcases Nat.even_or_odd t with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hk : 2 ≤ k := by
      by_contra! h
      interval_cases k <;> norm_num at heq <;> omega
    have hfour : 4 ∣ 2^k := Nat.pow_dvd_pow 2 hk
    obtain ⟨d, hd⟩ := hfour
    obtain ⟨u, hu⟩ := (ho.pow : Odd (b^m))
    rw [hm, pow_add, hu] at heq
    have hsquare : (2*u+1)*(2*u+1)+1 = 4*(u*u+u)+2 := by ring
    omega
  · obtain ⟨w, hw⟩ := odd_exponent_factor b ho m
    rw [← hm] at hw
    have hdiv : 2*w+1 ∣ 2^k := by rw [← heq, hw]; exact Nat.dvd_mul_left _ _
    have hone := odd_divisor_two_pow (show Odd (2*w+1) from ⟨w, rfl⟩) hdiv
    rw [hone, Nat.mul_one] at hw
    omega

private theorem four_dvd_large_divisor {d x : ℕ} (h : d ∣ 2^x) (hsize : 2 < d) : 4 ∣ d := by
  obtain ⟨k, _, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp h
  change 2^2 ∣ 2^k
  apply Nat.pow_dvd_pow 2
  by_contra! hk
  interval_cases k <;> norm_num at hsize

/-- With odd V the smaller factor of U²−V² is exactly 2. -/
theorem square_gap {U V x : ℕ} (hx : 1 ≤ x) (hV : Odd V) (hsize : 1 < V)
    (heq : 2^x + V^2 = U^2) : U = V+2 ∧ 2^x = 4*(V+1) := by
  have hpos : 0 < (2:ℕ)^x := by positivity
  have hlt : V < U := by nlinarith
  obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le hlt.le
  have hmul : 2^x = a*(U+V) := by rw [ha] at heq ⊢; nlinarith
  have hUodd : Odd (U^2) := by
    rw [← heq]
    exact ((show Even (2:ℕ) by decide).pow_of_ne_zero (by omega)).add_odd hV.pow
  have hU : Odd U := by
    rcases Nat.even_or_odd U with h | h
    · have heven : Even (U^2) := h.pow_of_ne_zero (by decide)
      simp only [Nat.even_iff] at heven
      simp only [Nat.odd_iff] at hUodd
      omega
    · exact h
  obtain ⟨u, hu⟩ := hU
  obtain ⟨v, hv⟩ := hV
  have htwo : a = 2 := by
    by_contra h
    have hA : 4 ∣ a := four_dvd_large_divisor (hmul ▸ Nat.dvd_mul_right _ _) (by omega)
    have hB : 4 ∣ U+V := four_dvd_large_divisor (hmul ▸ Nat.dvd_mul_left _ _) (by omega)
    omega
  rw [htwo] at ha hmul
  exact ⟨ha, by omega⟩

/-- The smaller odd square root is one below the indicated power of two. -/
theorem mersenne_square_root {U V x : ℕ} (hx : 2 ≤ x) (hV : Odd V) (hsize : 1 < V)
    (heq : 2^x + V^2 = U^2) : V+1 = 2^(x-2) := by
  obtain ⟨_, h⟩ := square_gap (by omega) hV hsize heq
  have hp : (2 : ℕ)^x = 4*2^(x-2) := by
    conv_lhs => rw [show x = 2+(x-2) by omega, pow_add]
    rfl
  omega

/-- The conclusion holds for arbitrary c, with no coprimality hypothesis. -/
theorem no_even_exponent_pair {b c x y z : ℕ} (hb : 1 < b) (hodd : Odd b)
    (hx : 1 ≤ x) (hy : 4 ≤ y) (hevenY : Even y) (hevenZ : Even z) :
    2^x+b^y ≠ c^z := by
  intro heq
  obtain ⟨t, ht⟩ := hevenY
  obtain ⟨m, hm⟩ := hevenZ
  rw [ht, hm, pow_add, pow_add] at heq
  have hsq : 2^x+(b^t)^2=(c^m)^2 := by simpa [pow_two] using heq
  obtain ⟨_, h⟩ := square_gap (by omega) hodd.pow (Nat.one_lt_pow (by omega) hb) hsq
  have hd : b^t+1 ∣ 2^x := by rw [h]; exact Nat.dvd_mul_left _ _
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  exact no_odd_perfect_power_plus_one hb hodd (by omega) hk

end BealMersenne
