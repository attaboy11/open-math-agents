import Mathlib

namespace EgyptianShift

/-- Elsholtz--Tao, section 2, equations (2.13), (2.14), (2.18) and (2.20),
specialized to a=1. A variable divisor of a shifted argument gives an
explicit witness for the first disjunct of the registered step. -/
theorem left_of_shift {p t b d : ℕ} (hd : 0 < d) (hp : p+t=4*b*d)
    (hdiv : t ∣ b+1) : ∃ a c D : ℕ, 0<a ∧ 0<c ∧ 0<D ∧ 4*a*c*D-1 ∣ c*p+a := by
  obtain ⟨c, hc⟩ := hdiv
  have hc0 : 0 < c := by
    by_contra! zero
    simp [Nat.eq_zero_of_le_zero zero] at hc
  refine ⟨1,c,d,by decide,hc0,hd,b,?_⟩
  have hd4 : 0 < 4*1*c*d := by positivity
  have e : 4*1*c*d-1+1=4*1*c*d := by omega
  have z := congrArg (fun x : ℕ => x*c) hp
  have g := congrArg (fun x : ℕ => x*b) e
  nlinarith

/-- If (p+3)/4 has a divisor b = 2 (mod 3), specialize the shift to t=3. -/
theorem of_divisor_at_three {p b : ℕ} (hp : p % 4 = 1)
    (hb : b % 3 = 2) (div : b ∣ (p+3)/4) :
    ∃ a c D : ℕ, 0<a ∧ 0<c ∧ 0<D ∧ 4*a*c*D-1 ∣ c*p+a := by
  obtain ⟨d, hd⟩ := div
  have hn : 0 < (p+3)/4 := by omega
  have hd0 : 0<d := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at hd
    omega
  apply left_of_shift (b:=b) (t:=3) (d:=d) hd0
  · have he : p+3 = 4*((p+3)/4) := by omega
    rw [he,hd]
    ring
  · omega

/-- The right disjunction on both nonsquare residues modulo five, directly
from 21 = 3 * 7. -/
theorem right_mod_five {p : ℕ} (hp : p%4=1) (h : p%5=2 ∨ p%5=3) :
    ∃ c d k s : ℕ, 0<c ∧ 0<d ∧ k*s=4*c*c*d+1 ∧ 4*c*d ∣ p+s := by
  rcases h with h|h
  · refine ⟨1,5,7,3,by decide,by decide,by decide,?_⟩
    change 20 ∣ p+3
    omega
  · refine ⟨1,5,3,7,by decide,by decide,by decide,?_⟩
    change 20 ∣ p+7
    omega

end EgyptianShift
#print axioms EgyptianShift.left_of_shift
#print axioms EgyptianShift.of_divisor_at_three
#print axioms EgyptianShift.right_mod_five
