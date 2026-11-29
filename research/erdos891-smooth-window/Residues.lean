import Mathlib.Data.Nat.ModEq

/-! Finite residue classification for the 9r⁴ branch of Erdős problem 891. -/

namespace SevenWindow

private theorem sieve_reduce_power (b n : ℕ) (period : b^12 ≡ 1 [MOD 1547]) :
    b^n ≡ b^(n%12) [MOD 1547] := by
  have h := (period.pow (n / 12)).mul_right (b ^ (n % 12))
  rw [one_pow, one_mul, ← pow_mul, ← pow_add] at h
  rwa [Nat.div_add_mod] at h

private theorem sieve_fourth (u v : ℕ) :
    9*(2^u*3^v)^4 = 9*(16^u*81^v) := by
  rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm u 4, Nat.mul_comm v 4,
    pow_mul, pow_mul 3]
  rfl

private theorem sieve_table :
    ∀ u v : Fin 12, let m := 9*(16^u.val*81^v.val)
      (m%7=1 ∨ m%7=2) ∨ (m%13=1 ∨ m%13=3) ∨
      (m%17=2 ∨ m%17=15) ∨ (m%91=74 ∧ (m%17=8 ∨ m%17=9)) := by
  decide +kernel

/-- The moduli 7, 13 and 17 handle 136 of the 144 exponent pairs. In the
remaining eight classes the candidate is 74 modulo 91 and ±8 modulo 17. -/
theorem residue_sieve (u v : ℕ) :
    let M := 9*(2^u*3^v)^4
    (M%7=1 ∨ M%7=2) ∨ (M%13=1 ∨ M%13=3) ∨
    (M%17=2 ∨ M%17=15) ∨ (M%91=74 ∧ (M%17=8 ∨ M%17=9)) := by
  dsimp only
  rw [sieve_fourth]
  let a : Fin 12 := ⟨u%12, Nat.mod_lt _ (by decide)⟩
  let b : Fin 12 := ⟨v%12, Nat.mod_lt _ (by decide)⟩
  have periodic : 9*(16^u*81^v) ≡ 9*(16^a.val*81^b.val) [MOD 1547] :=
    ((sieve_reduce_power 16 u (by decide)).mul (sieve_reduce_power 81 v (by decide))).mul_left 9
  have rem (m : ℕ) (divides : m ∣ 1547) :
      9*(16^u*81^v)%m = 9*(16^a.val*81^b.val)%m := Nat.ModEq.of_dvd divides periodic
  rw [rem 7 (by decide), rem 13 (by decide), rem 17 (by decide), rem 91 (by decide)]
  exact sieve_table a b

end SevenWindow
