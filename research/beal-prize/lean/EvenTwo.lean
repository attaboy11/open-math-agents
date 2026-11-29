import Mersenne
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Algebra.Order.Ring.Abs

namespace BealMersenne

private theorem odd_power_difference {a b : ℕ} (hab : a < b) (ha : Odd a) (hb : Odd b) (m : ℕ) :
    ∃ q : ℕ, Odd q ∧ (0 < m → 1 < q) ∧ b^(2*m+1) = a^(2*m+1) + (b-a)*q := by
  have hsum : a + (b-a) = b := by omega
  have hlarge : 1 < b := by obtain ⟨_, h⟩ := ha; omega
  have hsq : b^2 = a^2 + (b-a)*(b+a) := by
    have h : (b-a)*(b+a) + a^2 = (a+(b-a))^2 := by
      calc
        _ = (b-a)*((a+(b-a))+a)+a^2 := by rw [hsum]
        _ = _ := by ring
    rw [hsum] at h
    omega
  induction m with
  | zero => exact ⟨1, by decide, by omega, by simpa using hsum.symm⟩
  | succ m ih =>
    obtain ⟨q, hq, _, hpow⟩ := ih
    refine ⟨q*b^2 + a^(2*m+1)*(b+a), (hq.mul hb.pow).add_even ((hb.add_odd ha).mul_left _), ?_, ?_⟩
    · intro _
      have hpos : 1 ≤ q := by obtain ⟨_, h⟩ := hq; omega
      have h1 := Nat.mul_le_mul_right (b^2) hpos
      nlinarith only [h1, hlarge, Nat.zero_le (a^(2*m+1)*(b+a))]
    · rw [show 2*(m+1)+1 = (2*m+1)+2 by omega, pow_add b (2*m+1) 2, pow_add a (2*m+1) 2, hpow]
      calc
        _ = a^(2*m+1)*b^2 + (b-a)*(q*b^2) := by ring
        _ = _ := by conv_lhs => lhs; rw [hsq]
                    ring

private theorem odd_dvd_pow_two_eq_one {d k : ℕ} (hd : Odd d) (h : d ∣ 2^k) : d=1 := by
  obtain ⟨s, _, hs⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp h
  cases s with
  | zero => simpa using hs
  | succ s =>
    rw [pow_succ] at hs
    obtain ⟨w, hw⟩ := hd
    omega

/-- Distinct odd bases to the same odd exponent at least three never differ by a power of two. -/
theorem no_odd_power_difference_two {a b y k : ℕ} (ha : Odd a) (hb : Odd b)
    (hy : 3 ≤ y) (ho : Odd y) : 2^k+a^y ≠ b^y := by
  intro heq
  have hp : 0 < (2 : ℕ)^k := by positivity
  have hab : a < b := by
    by_contra! h
    have := Nat.pow_le_pow_left h y
    omega
  obtain ⟨m, hm⟩ := ho
  obtain ⟨q, hq, hlarge, hpow⟩ := odd_power_difference hab ha hb m
  rw [← hm] at hpow
  have : 2^k = (b-a)*q := by omega
  have hqone := odd_dvd_pow_two_eq_one hq (this ▸ Nat.dvd_mul_left _ _)
  have := hlarge (by omega)
  omega

/-- If the exponents on the power of two and the right side are even, y may have either parity. -/
theorem no_even_outer_exponents {b c x y z : ℕ} (hb : 1 < b) (hodd : Odd b)
    (hx : 1 ≤ x) (hy : 3 ≤ y) (hxe : Even x) (hze : Even z) :
    2^x+b^y ≠ c^z := by
  rcases Nat.even_or_odd y with hye | hyo
  · obtain ⟨m, hm⟩ := hye
    exact no_even_exponent_pair hb hodd hx (by omega) ⟨m, hm⟩ hze
  intro heq
  obtain ⟨i, hi⟩ := hxe
  obtain ⟨j, hj⟩ := hze
  let w := (2 : ℕ)^i
  let u := c^j
  have hwpos : 0 < w := by dsimp [w]; positivity
  have heven : Even w := (show Even (2:ℕ) by decide).pow_of_ne_zero (by omega)
  have hsq : w^2+b^y=u^2 := by simpa [w, u, hi, hj, pow_add, pow_two] using heq
  have hu : Odd u := (Nat.odd_pow_iff (by decide : 2 ≠ 0)).1
    (hsq ▸ (heven.pow_of_ne_zero (by decide : 2 ≠ 0)).add_odd hodd.pow)
  have hby : 0 < b^y := pow_pos (by omega) _
  have hlt : w < u := by nlinarith
  let d := u-w
  let e := u+w
  have hdiff : e-d = 2*w := by dsimp [d,e]; omega
  have hud : u = w+d := by dsimp [d]; omega
  have hm : d*e = b^y := by
    change d*(u+w) = b^y
    rw [hud] at hsq ⊢
    nlinarith only [hsq]
  have hdodd : Odd d := by
    rw [Nat.odd_iff] at hu ⊢
    rw [Nat.even_iff] at heven
    omega
  have heodd : Odd e := hu.add_even heven
  have hcop : Nat.gcd d e = 1 := by
    have hleft := Nat.gcd_dvd_left d e
    have hg := Nat.dvd_sub (Nat.gcd_dvd_right d e) hleft
    rw [hdiff] at hg
    have hp : 2*w = 2^(i+1) := by dsimp [w]; rw [pow_succ, mul_comm]
    rw [hp] at hg
    exact odd_dvd_pow_two_eq_one (hdodd.of_dvd_nat hleft) hg
  have hunit : IsUnit (gcd d e) := by simpa only [Nat.isUnit_iff, gcd_eq_nat_gcd] using hcop
  have hunit' : IsUnit (gcd e d) := by simpa only [gcd_eq_nat_gcd, Nat.gcd_comm e d] using hunit
  obtain ⟨a, ha⟩ := exists_eq_pow_of_mul_eq_pow hunit hm
  obtain ⟨t, ht⟩ := exists_eq_pow_of_mul_eq_pow hunit' (mul_comm d e ▸ hm)
  rw [ha] at hdodd
  rw [ht] at heodd
  have hA := (Nat.odd_pow_iff (by omega : y ≠ 0)).1 hdodd
  have hT := (Nat.odd_pow_iff (by omega : y ≠ 0)).1 heodd
  apply no_odd_power_difference_two (k:=i+1) hA hT hy hyo
  rw [← ha, ← ht, pow_succ]
  change w*2+d=e
  dsimp [e,d]
  omega

/-- A solution with a square right side requires both left-hand exponents to be odd. -/
theorem odd_left_exponents_of_even_right {b c x y z : ℕ} (hb : 1 < b) (hodd : Odd b)
    (hx : 1 ≤ x) (hy : 3 ≤ y) (hz : Even z) (heq : 2^x+b^y=c^z) :
    Odd x ∧ Odd y := by
  constructor
  · rcases Nat.even_or_odd x with h | h
    · exact False.elim (no_even_outer_exponents hb hodd hx hy h hz heq)
    · exact h
  · rcases Nat.even_or_odd y with ⟨k,hk⟩ | h
    · exact False.elim (no_even_exponent_pair hb hodd hx (by omega) ⟨k,hk⟩ hz heq)
    · exact h

end BealMersenne
