import Eight
import JacobiObstruction

/-! Infinite residue families excluded by parity modulo 8 and the Jacobi symbol
at a divisor of the right-hand base. These statements allow composite bases. -/
namespace BealJacobi

open scoped NumberTheorySymbols

theorem class_with_divisor {A B C d x y z : ℕ}
    (hA : 2 ∣ A) (hB : B % 8 = 3 ∨ B % 8 = 5) (hC : C % 8 = 7)
    (hd : d ∣ C) (hd4 : d % 4 = 3) (hJ : J((A : ℤ) | d) = 1)
    (hx : 3 ≤ x) (hz : 0 < z) : A^x + B^y ≠ C^z := by
  intro eqn
  exact even_obstruction hd hd4 hJ (even_middle hA hB hC hx eqn) hz eqn

theorem class_even {A B C x y z : ℕ}
    (hA : 2 ∣ A) (hB : B % 8 = 3 ∨ B % 8 = 5) (hC : C % 8 = 7)
    (hJ : J((A : ℤ) | C) = 1) (hx : 3 ≤ x) (hz : 0 < z) :
    A^x + B^y ≠ C^z :=
  class_with_divisor hA hB hC dvd_rfl (by omega) hJ hx hz

theorem two_class {B C x y z : ℕ}
    (hB : B % 8 = 3 ∨ B % 8 = 5) (hC : C % 8 = 7)
    (hx : 3 ≤ x) (hz : 0 < z) : 2^x + B^y ≠ C^z :=
  class_even (by decide) hB hC (two_character hC) hx hz

theorem shifted_family {q x y z : ℕ} (hq : q % 8 = 7) (hx : 3 ≤ x) (hz : 0 < z) :
    2^x + (q-2)^y ≠ q^z :=
  two_class (Or.inr (by omega)) hq hx hz

theorem shifted_pairwise {q : ℕ} (hq : q % 8 = 7) :
    Nat.Coprime 2 (q-2) ∧ Nat.Coprime 2 q ∧ Nat.Coprime (q-2) q := by
  have first : Nat.Coprime 2 (q-2) := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by omega))
  have second : Nat.Coprime 2 q := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by omega))
  refine ⟨first,second,?_⟩
  have third : Nat.Coprime (q-2) ((q-2)+2) := Nat.coprime_self_add_right.mpr first.symm
  simpa only [show q-2+2=q by omega] using third

#print axioms class_with_divisor
#print axioms two_class
#print axioms shifted_family
#print axioms shifted_pairwise
end BealJacobi
