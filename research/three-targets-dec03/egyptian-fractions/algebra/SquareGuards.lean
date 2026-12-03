import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.Tactic

namespace Erdos242SquareGuards

/-- A divisor of a primitive sum of two squares cannot be 3 modulo 4. -/
theorem no_three_divisor {a b q : ℕ} (hc : a.Coprime b) (hq : q % 4 = 3) :
    ¬q ∣ a^2 + b^2 := by
  intro hd
  have hs := ZMod.isSquare_neg_one_of_eq_sq_add_sq_of_coprime rfl hc
  obtain ⟨x, y, hxy⟩ :=
    Nat.eq_sq_add_sq_of_isSquare_mod_neg_one (ZMod.isSquare_neg_one_of_dvd hd hs)
  have h : (q : ZMod 4) = ((3 : ℕ) : ZMod 4) :=
    (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (by simpa using hq)
  rw [hxy, Nat.cast_add, Nat.cast_pow, Nat.cast_pow] at h
  exact (by decide : ∀ x y : ZMod 4, x^2+y^2 ≠ 3) x y h

/-- This family satisfies all three arithmetic guards of H2 separately from primality. -/
theorem square_guards (k : ℕ) :
    let p := (120*k+7)^2
    p % 24 = 1 ∧ p % 5 = 4 ∧
    ∀ q : ℕ, q % 4 = 3 → ¬q ∣ p+1 ∧ ¬q ∣ p+4 := by
  dsimp only
  have hr : ∀ m : ℕ, 0 < m → 120 % m = 0 →
      (120*k+7)^2 % m = 7^2 % m := by
    intro m hm h
    rw [Nat.pow_mod, Nat.add_mod, Nat.mul_mod, h]
    simpa only [Nat.zero_mul, Nat.zero_mod, Nat.zero_add, Nat.mod_mod] using
      (Nat.pow_mod 7 2 m).symm
  refine ⟨(hr 24 (by decide) (by decide)).trans (by decide),
    (hr 5 (by decide) (by decide)).trans (by decide), ?_⟩
  intro q hq
  refine ⟨?_, ?_⟩
  · simpa using no_three_divisor (a := 120*k+7) (b := 1) (by simp) hq
  · have hcop : (120*k+7).Coprime 2 := Nat.coprime_two_right.mpr ⟨60*k+3, by omega⟩
    simpa using no_three_divisor hcop hq

end Erdos242SquareGuards

#print axioms Erdos242SquareGuards.no_three_divisor
#print axioms Erdos242SquareGuards.square_guards
