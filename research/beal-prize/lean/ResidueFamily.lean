import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Tactic

namespace BealResidueFamily

private theorem sq_period {R : Type*} [Monoid R] (a : R) (ha : a^2=1) (n : ℕ) :
    a^n = a^(n%2) := by
  calc
    _ = a^(n%2 + 2*(n/2)) := congrArg (fun k => a^k) (Nat.mod_add_div n 2).symm
    _ = _ := by rw [pow_add,pow_mul,ha,one_pow,mul_one]

/-- For every q=7 mod 8, the primitive base triple (2,q-2,q) admits no
Beal solution. In fact only x≥3 and z>0 are needed. -/
theorem no_solution {q x y z : ℕ} (hq : q%8=7) (hx : 3≤x) (hz : 0<z) :
    2^x + (q-2)^y ≠ q^z := by
  intro he
  have qge : 2 ≤ q := by omega
  have q8 : (q : ZMod 8) = 7 := (ZMod.natCast_eq_natCast_iff q 7 8).2 hq
  have qm8 : ((q-2 : ℕ) : ZMod 8) = 5 := by rw [Nat.cast_sub qge, q8]; decide
  have vanish : (2 : ZMod 8)^x = 0 := by
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hx
    rw [ht,pow_add,show (2:ZMod 8)^3=0 by decide,zero_mul]
  have e8 := congrArg (fun t : ℕ => (t : ZMod 8)) he
  push_cast at e8
  change (2:ZMod 8)^x + ((q-2:ℕ):ZMod 8)^y = (q:ZMod 8)^z at e8
  rw [vanish,zero_add,qm8,q8,sq_period 5 (by decide),sq_period 7 (by decide)] at e8
  have ey : y%2=0 := by
    by_contra hy
    have hy1 : y%2=1 := by omega
    rcases (show z%2=0 ∨ z%2=1 by omega) with h|h <;> rw [hy1,h] at e8 <;> norm_num at e8
    · exact (by decide : (5:ZMod 8) ≠ 1) e8
    · exact (by decide : (5:ZMod 8) ≠ 7) e8
  have qOdd : Odd q := Nat.odd_iff.mpr (by omega)
  have js2 : jacobiSym 2 q = 1 := by
    rw [jacobiSym.at_two qOdd,ZMod.χ₈_nat_eq_if_mod_eight]
    simp [hq, show q%2=1 by omega]
  have js1 : jacobiSym (-1) q = -1 := by
    rw [jacobiSym.at_neg_one qOdd,ZMod.χ₄_nat_eq_if_mod_four]
    simp [show q%4=3 by omega, show q%2=1 by omega]
  have neg_even : (-2 : ZMod q)^y = 2^y := by
    have hy : Even y := Nat.even_iff.mpr ey
    exact hy.neg_pow 2
  have qm : ((q-2 : ℕ) : ZMod q) = -2 := by rw [Nat.cast_sub qge]; simp
  have e := congrArg (fun t : ℕ => (t : ZMod q)) he
  push_cast at e
  change (2 : ZMod q)^x + ((q-2:ℕ):ZMod q)^y = (q:ZMod q)^z at e
  rw [qm,neg_even,ZMod.natCast_self,zero_pow (by omega)] at e
  have ca : ((2^x : ℤ) : ZMod q) = ((- (2^y) : ℤ):ZMod q) := by
    push_cast
    exact eq_neg_of_add_eq_zero_left e
  have rem := (ZMod.intCast_eq_intCast_iff _ _ _).mp ca
  have j := jacobiSym.mod_left' rem
  rw [show -(2:ℤ)^y=(-1)*(2:ℤ)^y by ring,jacobiSym.mul_left,
    jacobiSym.pow_left,jacobiSym.pow_left,js2,js1] at j
  simp at j

#print axioms no_solution
end BealResidueFamily
