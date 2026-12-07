import Aggregate
import EulerLanes

namespace PackedAntisigma
open Finset

theorem and_mask_eq (a b : ℕ) : a &&& mask b = a % 2^b := by
  simp [mask,Nat.shiftLeft_eq]

def dNat (T : Jet) (bits : ℕ) := negpart (1+(T.pos <<< 32)) (T.neg <<< 32) bits
def jNat (T : Jet) (bits : ℕ) := negpart (T.derPos <<< 32) (T.derNeg <<< 32) bits

theorem negpart_cast (a b bits : ℕ) :
    (negpart a b bits : ZMod (2^bits)) = (a:ZMod (2^bits))-b := by
  unfold negpart
  split_ifs with h
  · rw [and_mask_eq,ZMod.natCast_mod,Nat.cast_sub h]
  · have hh : (b-a)%2^bits ≤ 2^bits := (Nat.mod_lt _ (by positivity)).le
    simp only [Nat.shiftLeft_eq,one_mul,and_mask_eq,ZMod.natCast_mod]
    rw [Nat.cast_sub hh,ZMod.natCast_mod,Nat.cast_sub (by omega)]
    simp

theorem denom_cast (T : Jet) (bits : ℕ) :
    (dNat T bits : ZMod (2^bits)) = ((1+jetValue T 1 : ℤ) : ZMod (2^bits)) := by
  rw [dNat,negpart_cast]
  simp only [jetValue,pow_one,Nat.shiftLeft_eq,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,
    Int.cast_add,Int.cast_mul,Int.cast_sub,Int.cast_natCast,Int.cast_one,Nat.cast_one]
  simp only [B,Nat.cast_pow,Nat.cast_ofNat]
  ring

theorem numerator_cast (T : Jet) (bits : ℕ) :
    (jNat T bits : ZMod (2^bits)) = ((jetDerivative T 1 : ℤ) : ZMod (2^bits)) := by
  rw [jNat,negpart_cast]
  simp only [jetDerivative,pow_one,Nat.shiftLeft_eq,Nat.cast_mul,Nat.cast_pow,Int.cast_mul,
    Int.cast_sub,Int.cast_natCast]
  simp only [B,Nat.cast_pow,Nat.cast_ofNat]
  ring

private theorem negpart_odd {a b k : ℕ} (ha : a % 2 = 1) (hb : b % 2 = 0) (hk : 0 < k) :
    negpart a b k % 2 = 1 := by
  have d : 2 ∣ 2^k := by exact dvd_pow_self _ (Nat.ne_of_gt hk)
  have ev := Nat.mod_eq_zero_of_dvd d
  have eq (x : ℕ) : (x &&& mask k) % 2 = x%2 := by
    rw [mask, Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ d]
  unfold negpart
  split_ifs with ord
  · rw [eq]; omega
  · rw [eq, Nat.one_shiftLeft]
    have er := eq (b-a)
    have bound : ((b-a) &&& mask k) < 2^k := by
      rw [mask,Nat.one_shiftLeft,Nat.and_two_pow_sub_one_eq_mod]
      apply Nat.mod_lt
      positivity
    omega

theorem denom_odd (T : Jet) {b : ℕ} (hb : 0 < b) : dNat T b % 2 = 1 := by
  apply negpart_odd
  · simp [Nat.shiftLeft_eq,Nat.add_mod,Nat.mul_mod]
  · simp [Nat.shiftLeft_eq,Nat.mul_mod]
  · exact hb

theorem candidate_bound (m h : ℕ) :
    packedSigma m h < 2^(32*(m+4+1)) := by
  unfold packedSigma
  rw [and_mask_eq]
  exact Nat.mod_lt _ (by positivity)

private theorem recover_product (d j b : ℕ) (hd : d%2=1) :
    (d : ZMod (2^b)) * ((LowBitInverse.inverse d b * j &&& mask b : ℕ) : ZMod (2^b)) = (j:ZMod (2^b)) := by
  rw [and_mask_eq,ZMod.natCast_mod,Nat.cast_mul,← mul_assoc]
  have inv := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (LowBitInverse.inverse_modEq d b hd)
  push_cast at inv
  rw [inv,one_mul]

def ProductOK (b d v j : ℕ) : Prop := (d : ZMod (2^b)) * (v : ZMod (2^b)) = (j:ZMod (2^b))

private theorem recover_ok (d j b : ℕ) (hd : d%2=1) :
    ProductOK b d (LowBitInverse.inverse d b * j &&& mask b) j :=
  recover_product d j b hd

theorem candidate_product (m h : ℕ) :
  let n := m+4
  let b := 32*(n+1)
  let t := tree n 1 h
  ProductOK b (dNat t b) (packedSigma m h) (jNat t b) := by
  let b := 32*(m+4+1)
  let t := tree (m+4) 1 h
  exact recover_ok (dNat t b) (jNat t b) b (denom_odd t (show 0 < b by dsimp [b]; omega))

#print axioms candidate_product
end PackedAntisigma
