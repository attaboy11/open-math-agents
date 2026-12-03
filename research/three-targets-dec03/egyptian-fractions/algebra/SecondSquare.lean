import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Tactic

open scoped NumberTheorySymbols
namespace Erdos242Obstruction

/-- If s is odd and is minus an odd square modulo 4d, the character (d/s) is nonnegative. -/
theorem jacobi_of_neg_square_mod {d s n : ℕ} (hd : 0 < d) (hs : Odd s) (hn : Odd n)
    (h : 4*d ∣ n^2+s) : 0 ≤ J((d : ℤ) | s) := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨u, hu⟩ : ∃ u : ℕ, u+1 = 4*d := ⟨4*d-1, by omega⟩
  have huodd : Odd u := Nat.odd_iff.mpr (by omega)
  have hui : (u : ℤ)+1 = 4*(d : ℤ) := by exact_mod_cast hu
  have hti : (n : ℤ)^2+s = 4*(d : ℤ)*t := by exact_mod_cast ht
  have hmod : s ≡ u*n^2 [MOD 4*d] := by
    apply Nat.modEq_iff_dvd.mpr
    refine ⟨(n : ℤ)^2 - t, ?_⟩
    push_cast
    linear_combination (n : ℤ)^2 * hui - hti
  have quadr : ((d : ℤ) % u) = (2*(d : ℤ))^2 % u := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨(d : ℤ), ?_⟩
    linear_combination -(d : ℤ) * hui
  have hnonneg : 0 ≤ J((d : ℤ) | u) := by
    rw [jacobiSym.mod_left' quadr, jacobiSym.pow_left]
    exact sq_nonneg _
  have huN : u ≠ 0 := huodd.pos.ne'
  have hnN : n^2 ≠ 0 := pow_ne_zero _ hn.pos.ne'
  calc
    0 ≤ J((d : ℤ) | u) * J((d : ℤ) | n)^2 := mul_nonneg hnonneg (sq_nonneg _)
    _ = J((d : ℤ) | u*n^2) := by rw [jacobiSym.mul_right' _ huN hnN, jacobiSym.pow_right]
    _ = J((d : ℤ) | s) := by
      rw [jacobiSym.mod_right' d (huodd.mul (hn.pow)), jacobiSym.mod_right' d hs]
      exact congrArg (jacobiSym (d : ℤ)) hmod.symm

/-- The second divisibility alternative in the reduction cannot hold with a square in place of p. -/
theorem second_square_impossible {c d k s n : ℕ} (hd : 0 < d)
    (hks : k*s = 4*c*c*d+1) : ¬ 4*c*d ∣ n^2+s := by
  intro h
  have hs : Odd s := (Nat.odd_mul.mp (show Odd (k*s) by
    rw [hks]
    exact ⟨2*c*c*d, by ring⟩)).2
  have h4d : 4*d ∣ n^2+s := dvd_trans (show 4*d ∣ 4*c*d from ⟨c,by ring⟩) h
  have by4 : 4 ∣ n^2+s := dvd_trans (dvd_mul_right 4 d) h4d
  have h4 := Nat.modEq_zero_iff_dvd.mpr by4
  change (n^2+s)%4=0%4 at h4
  rw [Nat.add_mod, Nat.pow_mod] at h4
  have hs2 := Nat.odd_iff.mp hs
  have hres : s%4=3 ∧ n%2=1 := by
    have hlt := Nat.mod_lt n (by decide : 0<4)
    interval_cases hm : n%4 <;> simp at h4 <;> omega
  have hpos := jacobi_of_neg_square_mod hd hs (Nat.odd_iff.mpr hres.2) h4d
  have hksi : (k : ℤ)*s = 4*c*c*d+1 := by exact_mod_cast hks
  have hmod : (-(2*(c : ℤ))^2 * (d : ℤ)) % s = (1 : ℤ) % s := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨(k : ℤ), ?_⟩
    linear_combination -hksi
  have hOne := jacobiSym.mod_left' hmod
  rw [jacobiSym.one_left, jacobiSym.mul_left, jacobiSym.neg _ hs,
    ZMod.χ₄_nat_three_mod_four hres.1, jacobiSym.pow_left] at hOne
  have hab := mul_nonneg (sq_nonneg (jacobiSym (2*(c : ℤ)) s)) hpos
  nlinarith

/-- The residue class selected by a valid second-branch template contains no square. -/
theorem second_square_residue_impossible {c d k s p n : ℕ} (hd : 0 < d)
    (hks : k*s = 4*c*c*d+1) (hp : 4*c*d ∣ p+s) : ¬ p ≡ n^2 [MOD 4*c*d] := by
  intro hm
  exact second_square_impossible hd hks (Nat.modEq_zero_iff_dvd.mp
    ((hm.add_right s).symm.trans (Nat.modEq_zero_iff_dvd.mpr hp)))

#print axioms jacobi_of_neg_square_mod
#print axioms second_square_impossible
#print axioms second_square_residue_impossible
end Erdos242Obstruction
