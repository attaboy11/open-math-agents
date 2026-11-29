import Mathlib.Data.Nat.ModEq

/-! Converse to the residue table in the finite sieve for the 9r⁴ case. -/
namespace WindowBox

private theorem reduce_power (b n : ℕ) (period : b^12 ≡ 1 [MOD 1547]) :
    b^n ≡ b^(n%12) [MOD 1547] := by
  have h := (period.pow (n/12)).mul_right (b^(n%12))
  rw [one_pow, one_mul, ←pow_mul, ←pow_add] at h
  rwa [Nat.div_add_mod] at h

private theorem indices_table :
    ∀ a b : Fin 12, let x := 9*(16^a.val*81^b.val)
      x%91=74 → (x%17=8 ∨ x%17=9) → a.val%3=2 ∧ b.val%6=4 := by
  decide +kernel

theorem residual_indices {u v M : ℕ} (shape : M=9*(2^u*3^v)^4)
    (r91 : M%91=74) (r17 : M%17=8 ∨ M%17=9) : u%3=2 ∧ v%6=4 := by
  have fourth : M=9*(16^u*81^v) := by
    rw [shape,mul_pow,←pow_mul,←pow_mul,Nat.mul_comm u 4,Nat.mul_comm v 4,
      pow_mul,pow_mul 3]
    rfl
  let a : Fin 12 := ⟨u%12,Nat.mod_lt _ (by decide)⟩
  let b : Fin 12 := ⟨v%12,Nat.mod_lt _ (by decide)⟩
  have per : M ≡ 9*(16^a.val*81^b.val) [MOD 1547] := by
    rw [fourth]
    exact ((reduce_power 16 u (by decide)).mul (reduce_power 81 v (by decide))).mul_left 9
  have e91 := Nat.ModEq.of_dvd (by decide : 91 ∣ 1547) per
  have e17 := Nat.ModEq.of_dvd (by decide : 17 ∣ 1547) per
  change M%91=_ at e91
  change M%17=_ at e17
  rw [e91] at r91
  rw [e17] at r17
  obtain ⟨ra,rb⟩ := indices_table a b r91 r17
  dsimp [a,b] at ra rb
  omega

end WindowBox
