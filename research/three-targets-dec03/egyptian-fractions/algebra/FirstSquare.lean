import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Tactic

namespace Erdos242Obstruction

open scoped NumberTheorySymbols

/-- Every positive divisor t of (m+1)/4 has Jacobi symbol +1 at m. -/
theorem jacobi_at_four_mul_sub_one (t d m : ℕ) (h : m+1=4*t*d) :
    J((t:ℤ) | m) = 1 := by
  induction t using Nat.strong_induction_on generalizing d with
  | h t ih =>
    have ht : t ≠ 0 := by rintro rfl; simp at h
    have hmd : m+1=4*(t*d) := by rw [h]; ring
    have hm4 : m%4=3 := by omega
    have hm2 : m%2=1 := by omega
    have hmodd := Nat.odd_iff.mpr hm2
    by_cases ht2 : t%2=0
    · let u := t/2
      have hu : t=2*u := by dsimp [u]; omega
      have hul : u<t := by dsimp [u]; omega
      have hsmall : m+1=4*u*(2*d) := by rw [h, hu]; ring
      have hu8 : m+1=8*(u*d) := by rw [hsmall]; ring
      have hm8 : m%8=7 := by omega
      have sym2 : J(2 | m)=1 := by
        rw [jacobiSym.at_two hmodd, ZMod.χ₈_nat_eq_if_mod_eight]
        simp [hm8,hm2]
      have symu := ih u hul (2*d) hsmall
      rw [hu, Nat.cast_mul, Nat.cast_ofNat, jacobiSym.mul_left, sym2, symu, one_mul]
    · have hto : Odd t := Nat.odd_iff.mpr (by omega)
      have me : (m:ℤ) ≡ -1 [ZMOD (t:ℤ)] := by
        apply Int.modEq_iff_dvd.mpr
        refine ⟨-(4*(d:ℤ)),?_⟩
        have hz : (m:ℤ)+1=4*(t:ℤ)*d := by exact_mod_cast h
        linarith only [hz]
      have negchar := jacobiSym.mod_left' me
      rw [jacobiSym.at_neg_one hto] at negchar
      rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hto) with h1|h3
      · rw [jacobiSym.quadratic_reciprocity_one_mod_four h1 hmodd, negchar,
            ZMod.χ₄_nat_one_mod_four h1]
      · rw [jacobiSym.quadratic_reciprocity_three_mod_four h3 hm4, negchar,
            ZMod.χ₄_nat_three_mod_four h3, neg_neg]

/-- No square, including an even one, admits the first certificate in the assigned disjunction. -/
theorem square_not_first (n a c d : ℕ) (ha : 0<a) (hc : 0<c) (hd : 0<d) :
    ¬ 4*a*c*d-1 ∣ c*n^2+a := by
  let m := 4*a*c*d-1
  have hpos : 0<4*a*c*d := by positivity
  have hm : m+1=4*(a*c)*d := by dsimp [m]; rw [Nat.sub_add_cancel (by omega)]; ring
  have odd_aux : m+1=4*(a*c*d) := by rw [hm]; ring
  have h4 : m % 4=3 := by omega
  have hodd : Odd m := Nat.odd_iff.mpr (by omega)
  intro divides
  change m ∣ c*n^2+a at divides
  obtain ⟨k,hk⟩ := divides
  have he : (c:ℤ)*n^2+a=(m:ℤ)*k := by exact_mod_cast hk
  have hcon : ((c:ℤ)*n)^2 ≡ -((a*c:ℕ):ℤ) [ZMOD (m:ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-((c:ℤ)*k),?_⟩
    push_cast
    linear_combination - (c:ℤ) * he
  have congr := jacobiSym.mod_left' hcon
  rw [jacobiSym.pow_left, jacobiSym.neg _ hodd, ZMod.χ₄_nat_three_mod_four h4,
      jacobi_at_four_mul_sub_one (a*c) d m hm] at congr
  nlinarith [sq_nonneg (J((c:ℤ)*n | m))]

/-- Each represented residue class for a fixed first-branch template is a quadratic nonresidue. -/
theorem first_square_residue_impossible {p n a c d : ℕ} (ha : 0<a) (hc : 0<c) (hd : 0<d)
    (hw : 4*a*c*d-1 ∣ c*p+a) : ¬ p ≡ n^2 [MOD 4*a*c*d-1] := by
  intro hm
  exact square_not_first n a c d ha hc hd (Nat.modEq_zero_iff_dvd.mp
    (((hm.mul_left c).add_right a).symm.trans (Nat.modEq_zero_iff_dvd.mpr hw)))

end Erdos242Obstruction

#print axioms Erdos242Obstruction.square_not_first
#print axioms Erdos242Obstruction.first_square_residue_impossible
