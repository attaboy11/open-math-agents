import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Tactic

/-! A Jacobi-symbol obstruction for sums with a square term.
The divisor used as modulus is allowed to be composite. -/
namespace BealJacobi

open scoped NumberTheorySymbols

/-- If a divisor of the right base is 3 modulo 4 and the first base has Jacobi
symbol +1 there, the second exponent cannot be even. No assumption on the
Jacobi symbol of the second base is needed. -/
theorem even_obstruction {A B C d x y z : ℕ}
    (hd : d ∣ C) (hd4 : d % 4 = 3) (hA : J((A : ℤ) | d) = 1)
    (hy : Even y) (hz : 0 < z) : A^x + B^y ≠ C^z := by
  intro heq
  have e : (A : ℤ)^x + (B : ℤ)^y = (C : ℤ)^z := by exact_mod_cast heq
  have hdiv : (d : ℤ) ∣ (C : ℤ)^z := by
    exact_mod_cast hd.trans (dvd_pow_self C (by omega : z ≠ 0))
  have congr : (A : ℤ)^x ≡ -((B : ℤ)^y) [ZMOD d] := by
    apply Int.modEq_iff_dvd.mpr
    rw [show -((B : ℤ)^y) - (A : ℤ)^x = -((C : ℤ)^z) by linarith]
    exact dvd_neg.mpr hdiv
  have chars := jacobiSym.mod_left' congr
  obtain ⟨r,hr⟩ := hy
  rw [jacobiSym.pow_left, hA, one_pow, jacobiSym.neg _ (Nat.odd_iff.mpr (Nat.odd_of_mod_four_eq_three hd4)),
    ZMod.χ₄_nat_three_mod_four hd4, hr, pow_add, jacobiSym.mul_left] at chars
  nlinarith [sq_nonneg (J((B : ℤ)^r | d))]

/-- The supplementary law for 2 handles every modulus congruent to 7 modulo 8. -/
theorem two_character {d : ℕ} (hd : d % 8 = 7) : J(2 | d) = 1 := by
  have hodd : d % 2 = 1 := by omega
  rw [jacobiSym.at_two (Nat.odd_iff.mpr hodd), ZMod.χ₈_nat_eq_if_mod_eight]
  simp [hd,hodd]

#print axioms even_obstruction
#print axioms two_character
end BealJacobi
