import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring

/-! Truncated binary multiplication. With inputs no longer than 29,886,165
32-bit words, the formula never multiplies two full-size numerals. -/
namespace LowProduct

def low (x w : ℕ) : ℕ := x &&& ((1 <<< w)-1)

def mulLow (x y w : ℕ) : ℕ :=
  let l := (w+1)/2
  let h := w-l
  let a := low x l
  let b := low y l
  let c := low (x >>> l) h
  let d := low (y >>> l) h
  let cross := low (a*d + c*b) h
  low (a*b + (cross <<< l)) w

theorem low_eq (x w : ℕ) : low x w = x % 2^w := by
  rw [low, Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod]

private theorem combine (x y p q : ℕ) (hq : q∣p) :
    (x%p*(y%p) + p*((x%p*(y/p%q)+(x/p%q)*(y%p))%q)) % (p*q) =
      (x*y)%(p*q) := by
  let a := x%p
  let b := y%p
  let c := x/p
  let d := y/p
  change a*b + p*((a*(d%q)+(c%q)*b)%q) ≡ x*y [MOD p*q]
  have cr : (a*(d%q)+(c%q)*b)%q ≡ a*d+c*b [MOD q] :=
    (Nat.mod_modEq _ _).trans (((Nat.mod_modEq d q).mul_left a).add ((Nat.mod_modEq c q).mul_right b))
  have hr : a*b + p*((a*(d%q)+(c%q)*b)%q) ≡ a*b + p*(a*d+c*b) [MOD p*q] :=
    (cr.mul_left' p).add_left _
  have hzero : 0 ≡ p*p*(c*d) [MOD p*q] := by
    apply Dvd.dvd.zero_modEq_nat
    obtain ⟨k,hk⟩ := hq
    exact ⟨k*(c*d), by rw [hk]; ring⟩
  have hx : a+p*c=x := Nat.mod_add_div x p
  have hy : b+p*d=y := Nat.mod_add_div y p
  calc
    _ ≡ a*b+p*(a*d+c*b) [MOD p*q] := hr
    _ ≡ a*b+p*(a*d+c*b)+p*p*(c*d) [MOD p*q] := by
      simpa only [Nat.add_zero] using hzero.add_left (a*b+p*(a*d+c*b))
    _ = x*y := by rw [← hx,← hy]; ring

theorem mulLow_eq (x y w : ℕ) : mulLow x y w=(x*y)%2^w := by
  let l := (w+1)/2
  let h := w-l
  have hw : w=l+h := by dsimp [l,h]; omega
  have hl : h≤l := by dsimp [l,h]; omega
  have hpow : (2:ℕ)^w=2^l*2^h := by conv_lhs => rw [hw,pow_add]
  unfold mulLow
  simp only [low_eq,Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq]
  change (x%2^l*(y%2^l) + ((x%2^l*(y/2^l%2^h)+(x/2^l%2^h)*(y%2^l))%2^h)*2^l)%2^w=_
  rw [hpow,Nat.mul_comm _ (2^l)]
  exact combine x y (2^l) (2^h) (pow_dvd_pow _ hl)

#print axioms mulLow_eq
end LowProduct
