import ResidueFamily
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

namespace BealResidueFamily

private theorem odd_square_eight {m : ℕ} (hm : Odd m) : m^2%8=1 := by
  have ho := Nat.odd_iff.mp hm
  have h : m%8=1 ∨ m%8=3 ∨ m%8=5 ∨ m%8=7 := by omega
  calc m^2%8 = (m%8)^2%8 := Nat.pow_mod m 2 8
       _ = 1 := by rcases h with e|e|e|e <;> rw [e]

/-- No one positive numerical modulus rules out the whole family. Both the
chosen denominator and the common exponent can exceed an arbitrary threshold. -/
theorem fixed_modulus_limit {M T : ℕ} (positive : 0<M) :
    ∃ q E : ℕ, T < q ∧ T < E ∧ 3 ≤ E ∧ q%8=7 ∧
      2^E + (q-2)^E ≡ q^E [MOD M] := by
  obtain ⟨k,m,odd,hm⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.ne_of_gt positive)
  let q := 2+(5+8*T)*m^2
  let E := (2^k).totient*(k+T+3)
  have mp : 0<m := Nat.pos_of_ne_zero (by rintro rfl; simp at odd)
  have fact : 0<(2^k).totient := Nat.totient_pos.mpr (by positivity)
  have heavy := Nat.le_mul_of_pos_left (k+T+3) fact
  have et : k≤E ∧ T<E ∧ 3≤E := by dsimp [E]; omega
  have mt : 5+8*T ≤ (5+8*T)*m^2 := Nat.le_mul_of_pos_right _ (Nat.pow_pos mp)
  have qt : T<q ∧ 2≤q := by dsimp [q]; omega
  have lower : q-2 = (5+8*T)*m^2 := by dsimp [q]; omega
  have q8 : q%8=7 := by
    dsimp [q]
    rw [Nat.add_mod, Nat.mul_mod, odd_square_eight odd]
    simp
  have dq : m ∣ q-2 := by
    rw [lower]
    exact ⟨(5+8*T)*m, by ring⟩
  have qmod : 2 ≡ q [MOD m] := (Nat.modEq_iff_dvd' qt.2).mpr dq
  have mzero : (q-2)^E ≡ 0 [MOD m] := Nat.modEq_zero_iff_dvd.mpr
      (dvd_trans dq (dvd_pow_self _ (by omega : E≠0)))
  have oddpart : 2^E+(q-2)^E ≡ q^E [MOD m] := by
    simpa using (qmod.pow E).add mzero
  have oddq : Odd q := Nat.odd_iff.mpr (by omega)
  have oddb : Odd (q-2) := Nat.odd_iff.mpr (by omega)
  have euler (a : ℕ) (h : Odd a) : a^E ≡ 1 [MOD 2^k] := by
    dsimp [E]
    rw [pow_mul]
    have eu := Nat.ModEq.pow_totient (h.coprime_two_right.pow_right k)
    simpa using eu.pow (k+T+3)
  have van : 2^E ≡ 0 [MOD 2^k] :=
    Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow 2 et.1)
  have evenpart : 2^E+(q-2)^E ≡ q^E [MOD 2^k] := by
    have one : 2^E+(q-2)^E ≡ 1 [MOD 2^k] := by simpa using van.add (euler _ oddb)
    exact one.trans (euler _ oddq).symm
  refine ⟨q,E,qt.1,et.2.1,et.2.2,q8,?_⟩
  rw [hm]
  exact (Nat.modEq_and_modEq_iff_modEq_mul (odd.coprime_two_left.pow_left k)).mp ⟨evenpart,oddpart⟩

/-- Even testing *every* positive modulus through K simultaneously has a false
positive on the family. The same large E works for all three exponents and
every tested modulus, while no eligible exponents give an integer equality. -/
theorem fixed_menu_limit {K T : ℕ} :
    ∃ q E : ℕ, T < q ∧ T < E ∧ 3 ≤ E ∧ q%8=7 ∧
      (∀ m : ℕ, 0<m → m≤K → 2^E + (q-2)^E ≡ q^E [MOD m]) ∧
      (∀ x y z : ℕ, 3≤x → 3≤y → 3≤z → 2^x+(q-2)^y ≠ q^z) := by
  obtain ⟨q,E,hq,he,h3,h8,h⟩ :=
    fixed_modulus_limit (M := K.factorial) (T := T) (Nat.factorial_pos K)
  refine ⟨q,E,hq,he,h3,h8,?_,?_⟩
  · exact fun m pos small => Nat.ModEq.of_dvd (Nat.dvd_factorial pos small) h
  · exact fun x y z hx _ hz => no_solution h8 hx (by omega)

#print axioms fixed_modulus_limit
#print axioms fixed_menu_limit
end BealResidueFamily
