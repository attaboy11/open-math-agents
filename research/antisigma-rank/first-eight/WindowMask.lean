import EulerLanes
import HyperbolaTree
import LocalMask
import BandRank
namespace AntisigmaPacked
open ArithmeticFunction OMA.S_oeis_a231364

def windowMask (base l d s : ℕ) : ℕ :=
  let top := half * fastOnes l
  let low := (half-1) * fastOnes l
  let shifted := (s / radix^d) % radix^l
  let target := s % radix^l + fastRamp l*d + fastOnes l*(base*d+d*(d+1)/2)
  top ^^^ (((shifted ^^^ target) + low) &&& top)

theorem window_bit {base l i d : ℕ} (a : ℕ → ℕ) (hd : d ≤ 4) (hi : i < l)
    (hA : ∀ j < l+4, a j < half)
    (hT : ∀ j < l, a j + j*d + (base*d+d*(d+1)/2) < half) :
    (windowMask base l d (pack (l+4) a)).testBit (32*i+31) =
      decide (a (i+d) = a i + i*d + (base*d+d*(d+1)/2)) := by
  have hb : half < radix := by decide
  have low : pack (l+4) a % radix^l = pack l a :=
    pack_low l 4 a (fun j hj => (hA j (by omega)).trans hb)
  have shift : (pack (l+4) a / radix^d) % radix^l = pack l (fun j => a (j+d)) := by
    rw [show l+4 = d + (l + (4-d)) by omega, pack_high, pack_low]
    · intro j hj
      exact (hA _ (by omega)).trans hb
    · intro j hj
      exact (hA _ (by omega)).trans hb
  have ofast : fastOnes l = ones l := (ones_fast l).symm
  have rfast : fastRamp l = ramp l := by rw [fastRamp,ofast,ramp_fast]
  have target : pack l a + ramp l*d + ones l*(base*d+d*(d+1)/2) =
      pack l (fun j => a j + j*d + (base*d+d*(d+1)/2)) := by
    rw [Nat.mul_comm (ramp l), Nat.mul_comm (ones l), ← const_pack]
    unfold ramp
    rw [← pack_scale, pack_add, pack_add]
    apply pack_ext
    intro j _
    simp [Nat.mul_comm]
  simpa only [windowMask,low,shift,ofast,rfast,target,equalityMask,const_pack] using
    (compare_lanes (f := fun j => a (j+d)) (g := fun j => a j+j*d+(base*d+d*(d+1)/2))
      (fun j hj => hA _ (by omega)) hT hi)


theorem offset_eval (base l s d : ℕ) :
    LocalCompute.offsetMask base l s d = windowMask base l d s := by
  let o := fastOnes l
  have low : o*half-o = (half-1)*o := by
    rw [Nat.sub_mul, Nat.one_mul, Nat.mul_comm]
  have m (x : ℕ) : x &&& (radix^l-1) = x % radix^l := by
    change x &&& ((2^32)^l-1) = x % (2^32)^l
    rw [←pow_mul, Nat.and_two_pow_sub_one_eq_mod]
  simp only [LocalCompute.offsetMask, LocalCompute.pow32, windowMask, Nat.shiftLeft_eq,
    Nat.one_mul, Nat.shiftRight_eq_div_pow, pow_mul, ← show radix=2^32 from rfl,
    ← show half=2^31 from rfl, m]
  change (o*half) ^^^ (((_ ^^^ _) + (o*half-o)) &&& (o*half)) =
    (half*o) ^^^ (((_ ^^^ _) + ((half-1)*o)) &&& (half*o))
  rw [low,Nat.mul_comm o half]
  rfl

theorem window_antisigma_bit {base l i d : ℕ} (basepos : 0<base) (endBound : base+l ≤ 29886161)
    (hi : i<l) (hd : d≤4) :
    (LocalCompute.offsetMask base l (pack (l+4) (fun k => sigma 1 (base+k))) d).testBit (32*i+31) =
      decide (antisigma (base+i+d) = antisigma (base+i)) := by
  rw [offset_eval, window_bit (fun j => sigma 1 (base+j)) hd hi]
  · apply decide_eq_decide.mpr
    rw [same_iff (by omega : 0 < base+i)]
    rw [Nat.add_assoc base i d, Nat.add_mul]
    constructor <;> omega
  · intro j hj
    exact sigma_lane (by omega)
  · intro j hj
    have := (sigma_offset_lane (i:=base+j) (d:=d) (by omega) hd).2
    rw [Nat.add_mul] at this
    omega

theorem window_tree_bit {base l i d Q h : ℕ} (basepos : 0<base) (endBound : base+l ≤ 29886161)
    (cap : base+l+3 < (Q+1)^2) (cover : Q≤2^h) (hi : i<l) (hd : d≤4) :
    (LocalCompute.offsetMask base l (LocalCompute.tree base (base+l+3) Q 1 h) d).testBit (32*i+31) =
      decide (antisigma (base+i+d) = antisigma (base+i)) := by
  rw [LocalSigma.mask_tree_pack base l Q h basepos cap cover]
  exact window_antisigma_bit basepos endBound hi hd

#print axioms window_tree_bit
end AntisigmaPacked
