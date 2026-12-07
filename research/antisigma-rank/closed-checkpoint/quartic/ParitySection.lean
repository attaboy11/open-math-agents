import PackedEvaluation
import Mathlib

/-! Parity filtering at plus and minus 2^16. The two inputs use 16 bits per coefficient,
and each output naturally spaces one parity class in independent base-2^32 lanes. -/
namespace AntisigmaSections
open Finset AntisigmaPacked

section
variable {R : Type*} [CommRing R]

def evalSeq (f : ℕ → R) (K : ℕ) (x : R) := ∑ i ∈ range K, f i*x^i

theorem parity_filter (f : ℕ → R) (L : ℕ) (x : R) :
    evalSeq f (2*L) x + evalSeq f (2*L) (-x) =
         2 * evalSeq (fun j => f (2*j)) L (x^2) ∧
    evalSeq f (2*L) x - evalSeq f (2*L) (-x) =
         2 * x * evalSeq (fun j => f (2*j+1)) L (x^2) := by
  induction L with
  | zero => simp [evalSeq]
  | succ k ih =>
    have ev : 2*(k+1) = 2*k+1+1 := by omega
    have expand (y : R) : evalSeq f (2*(k+1)) y =
      evalSeq f (2*k) y + f (2*k)*y^(2*k) + f (2*k+1)*y^(2*k+1) := by
      simp only [evalSeq,ev,sum_range_succ]
    have e (z : R) : (z^2)^k = z^(2*k) := (pow_mul _ _ _).symm
    have sign : (-x)^(2*k)=x^(2*k) := by rw [pow_mul,neg_sq,←pow_mul]
    have ex (g : ℕ → R) : evalSeq g (k+1) (x^2)=evalSeq g k (x^2)+g k*x^(2*k) := by
      simp only [evalSeq,sum_range_succ,e]
    rw [expand,expand,ex,ex,pow_succ,pow_succ,sign]
    constructor
    · linear_combination ih.1
    · linear_combination ih.2
end

theorem cast_pack {R : Type*} [CommRing R] (f : ℕ → ℕ) (L : ℕ) :
    ((pack L f : ℕ) : R) = evalSeq (fun i => (f i : R)) L ((2:R)^32) := by
  rw [pack_sum]
  simp only [evalSeq, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]
  apply sum_congr rfl
  intro i hi
  rw [mul_comm]
  rfl

theorem signed_pack (f : ℕ → ℕ) (L : ℕ) {R : Type*} [CommRing R]
    (u v : R) (hp : u = evalSeq (fun i => (f i : R)) (2*L) (2^16))
    (hm : v = evalSeq (fun i => (f i : R)) (2*L) (-(2^16))) :
    u+v = 2*(pack L (fun j => f (2*j)) : ℕ) ∧
    u-v = (2*2^16)*(pack L (fun j => f (2*j+1)) : ℕ) := by
  rw [hp,hm]
  have h := parity_filter (fun i => (f i : R)) L (2^16)
  have b : ((2:R)^16)^2=(2:R)^32 := by rw [←pow_mul]
  simp only [b] at h
  rw [cast_pack,cast_pack]
  exact h

private theorem val_scaled {q c v : ℕ} (hc : 0<c) :
    ((↑(c*v) : ZMod (c*q)).val / c) = v%q := by
  by_cases zero : q=0
  · subst q
    simpa [Nat.mul_div_cancel_left _ hc]
  have pos : 0<c*q := Nat.mul_pos hc (by omega)
  haveI : NeZero (c*q) := ⟨by omega⟩
  rw [ZMod.val_natCast,Nat.mul_mod_mul_left,Nat.mul_div_cancel_left _ hc]

theorem recover_sections (f : ℕ → ℕ) (L : ℕ)
    (hf : ∀ i < 2*L, f i < radix)
    (u v : ZMod ((2*2^16)*radix^L))
    (hp : u = evalSeq (fun i => (f i : ZMod ((2*2^16)*radix^L))) (2*(L+1)) (2^16))
    (hm : v = evalSeq (fun i => (f i : ZMod ((2*2^16)*radix^L))) (2*(L+1)) (-(2^16))) :
    (u+v).val / 2 % radix^L = pack L (fun j => f (2*j)) ∧
    (u-v).val / (2*2^16) = pack L (fun j => f (2*j+1)) := by
  have h := signed_pack f (L+1) u v hp hm
  let q := radix^L
  have qpos : 0 < q := by dsimp [q,radix]; positivity
  haveI : NeZero ((2*2^16)*radix^L) := ⟨by positivity⟩
  have ev := congrArg ZMod.val h.1
  have od := congrArg ZMod.val h.2
  have ec : ((2:ZMod ((2*2^16)*radix^L))*(pack (L+1) (fun j=>f (2*j)) : ℕ)).val =
      (2*pack (L+1) (fun j=>f (2*j))) % ((2*2^16)*radix^L) := by
    rw [← ZMod.val_natCast]; push_cast; rfl
  have oc : (((2*2^16:ℕ)*pack (L+1) (fun j=>f (2*j+1)) : ℕ) : ZMod ((2*2^16)*radix^L)) =
      (2*2^16)*(pack (L+1) (fun j=>f (2*j+1)) : ℕ) := by push_cast; norm_num
  constructor
  · rw [ev,ec,Nat.mul_assoc,Nat.mul_mod_mul_left,Nat.mul_div_cancel_left _ (by decide),
      Nat.mod_mod_of_dvd _ (dvd_mul_left _ _),pack_low]
    exact fun j hj => hf _ (by omega)
  · rw [od,←oc,val_scaled (by decide),pack_low]
    exact fun j hj => hf _ (by omega)

#print axioms signed_pack
#print axioms recover_sections
end AntisigmaSections
