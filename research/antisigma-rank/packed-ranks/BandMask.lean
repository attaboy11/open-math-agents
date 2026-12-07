import PackedEvaluation
import Neighbors

/-! Conversion between the four packed comparisons and actual divisor-sum collisions. -/
namespace AntisigmaPacked
open OMA.S_oeis_a231364 ArithmeticFunction
def fastOnes (l : ℕ) := (radix^l-1)/(radix-1)
def fastRamp (l : ℕ) := (l*radix^l+1-(fastOnes l+radix^l))/(radix-1)

theorem const_pack (l c : ℕ) : pack l (fun _ => c) = c * ones l := by
  simpa [ones] using pack_scale l c (fun _ => 1)

def bandMask (l d s : ℕ) : ℕ :=
  let top := half * fastOnes l
  let low := (half-1) * fastOnes l
  let shifted := (s / radix^d) % radix^l
  let target := s % radix^l + fastRamp l*d + fastOnes l*(d*(d+1)/2)
  top ^^^ (((shifted ^^^ target) + low) &&& top)

theorem band_bit {l i d : ℕ} (a : ℕ → ℕ) (hd : d ≤ 4) (hi : i < l)
    (hA : ∀ j < l+4, a j < half)
    (hT : ∀ j < l, a j + j*d + d*(d+1)/2 < half) :
    (bandMask l d (pack (l+4) a)).testBit (32*i+31) =
      decide (a (i+d) = a i + i*d + d*(d+1)/2) := by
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
  have target : pack l a + ramp l*d + ones l*(d*(d+1)/2) =
      pack l (fun j => a j + j*d + d*(d+1)/2) := by
    rw [Nat.mul_comm (ramp l), Nat.mul_comm (ones l), ← const_pack]
    unfold ramp
    rw [← pack_scale, pack_add, pack_add]
    apply pack_ext
    intro j _
    simp [Nat.mul_comm]
  simpa only [bandMask,low,shift,ofast,rfast,target,equalityMask,const_pack] using
    (compare_lanes (f := fun j => a (j+d)) (g := fun j => a j+j*d+d*(d+1)/2)
      (fun j hj => hA _ (by omega)) hT hi)

private theorem tri_succ (n : ℕ) : (n+1)*(n+2)/2 = n*(n+1)/2 + (n+1) := by
  rw [show (n+1)*(n+2) = n*(n+1)+2*(n+1) by ring, Nat.add_mul_div_left _ _ (by decide)]

theorem tri_shift (n d : ℕ) :
    (n+d)*(n+d+1)/2 = n*(n+1)/2 + n*d + d*(d+1)/2 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show n+(d+1) = n+d+1 by omega]
    rw [tri_succ,tri_succ,ih]
    ring

theorem same_iff {n d : ℕ} (hn : 0<n) :
    antisigma (n+d) = antisigma n ↔ sigma 1 (n+d) = sigma 1 n+n*d+d*(d+1)/2 := by
  have h := AntisigmaCensus.ant_sigma hn
  have h' := AntisigmaCensus.ant_sigma (n := n+d) (by omega)
  rw [Nat.mul_comm (n+1)] at h
  rw [Nat.mul_comm (n+d+1),tri_shift] at h'
  omega

theorem sigma_band_bit {i d : ℕ} (hi : i < 29886161) (hn : 0 < i) (hd : d ≤ 4) :
    (bandMask 29886161 d (pack (29886161+4) (sigma 1))).testBit (32*i+31) =
    decide (antisigma (i+d) = antisigma i) := by
  have sb {j : ℕ} (hj : j < 29886161+4) : sigma 1 j ≤ 179317000 := by
    by_cases zero : j = 0
    · simp [zero]
    have h := AntisigmaSearch.sigmaPrimorialBound (k:=j) (by omega) (by omega)
    rw [← sigma_one_apply] at h
    omega
  rw [band_bit (sigma 1) hd hi]
  · exact decide_eq_decide.mpr (same_iff hn).symm
  · intro j hj
    have := sb hj
    change _ < 2147483648
    omega
  · intro j hj
    have := sb (j:=j) (by omega)
    have bd1 := Nat.mul_le_mul_left j hd
    have bd2 := Nat.mul_le_mul hd (show d+1 ≤ 5 by omega)
    change _ < 2147483648
    omega
end AntisigmaPacked
