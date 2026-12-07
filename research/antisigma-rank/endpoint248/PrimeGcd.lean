import Mathlib
/-! Sound primality checks for the A231364 finite range using factorial GCDs. -/
namespace AntisigmaSearch

theorem prime_of_gcd_factorial {p r : ℕ} (hp : 2 ≤ p) (hb : p < (r+1)^2)
    (hg : Nat.gcd p r.factorial = 1) : p.Prime := by
  by_contra hn
  have sq := Nat.minFac_sq_le_self (by omega : 0 < p) hn
  have hr : p.minFac ≤ r := by
    by_contra! h
    have hl : (r+1)^2 ≤ p.minFac^2 := Nat.pow_le_pow_left (by omega) _
    omega
  have hd := Nat.dvd_gcd (Nat.minFac_dvd p) (Nat.dvd_factorial (Nat.minFac_pos _) hr)
  rw [hg] at hd
  have hle := Nat.le_of_dvd (by decide : 0 < 1) hd
  have hl := (Nat.minFac_prime (show p ≠ 1 by omega)).two_le
  omega

private def f9 : ℕ := eval% Nat.factorial 9
private def f75 : ℕ := eval% Nat.factorial 75
private def f5500 : ℕ := eval% Nat.factorial 5500
set_option maxRecDepth 16000 in
private theorem fact5500 : Nat.factorial 5500 = f5500 := by decide +kernel

def primeFlag (n : ℕ) : Bool :=
  if n ≤ 9 then n==2 || n==3 || n==5 || n==7
  else if n ≤ 81 then Nat.gcd n f9 == 1
  else if n ≤ 5625 then Nat.gcd n f75 == 1
  else decide (n ≤ 30250000) && Nat.gcd n f5500 == 1

theorem primeFlag_sound {n : ℕ} (h : primeFlag n = true) : n.Prime := by
  unfold primeFlag at h
  split at h
  · simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with ((rfl | rfl) | rfl) | rfl <;> decide
  split at h
  · apply prime_of_gcd_factorial (r:=9) (by omega) (by omega)
    simpa [show Nat.factorial 9 = f9 by decide +kernel] using h
  split at h
  · apply prime_of_gcd_factorial (r:=75) (by omega) (by omega)
    simpa [show Nat.factorial 75 = f75 by decide +kernel] using h
  · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    apply prime_of_gcd_factorial (r:=5500) (by omega) (by omega)
    simpa only [fact5500] using h.2
end AntisigmaSearch
