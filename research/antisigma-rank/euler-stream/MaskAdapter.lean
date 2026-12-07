import PackedCompute
import BandRank

/-! The executable mask and expected flags implement the abstract band comparison. -/
namespace PackedAntisigma
open AntisigmaPacked

theorem matchMask_eq_bandMask (s n d : ℕ) :
    matchMask s n d = bandMask (n+1) d s := by
  let q := radix^(n+1)
  let o := fastOnes (n+1)
  have ramp : fastRamp (n+1) = (n*q+1-o)/(radix-1) := by
    dsimp only [fastRamp,q,o]
    congr 1
    rw [Nat.succ_mul]
    omega
  have low : o*half-o = (half-1)*o := by
    rw [Nat.sub_mul, Nat.one_mul,Nat.mul_comm]
  have m (x : ℕ) : x &&& (radix^(n+1)-1) = x % radix^(n+1) := by
    change x &&& ((2^32)^(n+1)-1) = x % (2^32)^(n+1)
    rw [←pow_mul, Nat.and_two_pow_sub_one_eq_mod]
  simp only [matchMask,bandMask,Nat.shiftLeft_eq,Nat.one_mul,Nat.shiftRight_eq_div_pow,pow_mul,
    ← show radix=2^32 from rfl, ← show half=2^31 from rfl,m,ramp]
  change (o*half) ^^^ (((_ ^^^ _) + (o*half-o)) &&& (o*half)) =
    (half*o) ^^^ (((_ ^^^ _) + ((half-1)*o)) &&& (half*o))
  rw [low,Nat.mul_comm o half]
  rfl

theorem expected1_full : expected1 29886160 = knownStarts := by
  unfold expected1
  rw [show ([0,1,5,8585,16119,29886159] : List ℕ).filter (· ≤ 29886160) =
    [0,1,5,8585,16119,29886159] by decide]
  simp only [List.foldl_cons,List.foldl_nil,Nat.zero_or,knownStarts,flags,laneFlag]

def legacyExpected (N : Nat) := ([0,1,5,8585,16119,29886159].filter (· ≤ N)).foldl
  (fun a i => a+(1 <<< (32*i+31))) 0

private theorem orderedFlags (l : List ℕ) (hl : l.Pairwise (· < ·)) (acc : ℕ)
    (small : ∀ i ∈ l, acc < 2^(32*i+31)) :
    l.foldl (fun a i => a+(1 <<< (32*i+31))) acc =
      l.foldl (fun a i => a ||| (1 <<< (32*i+31))) acc := by
  induction l generalizing acc with
  | nil => rfl
  | cons i tail ih =>
    have lt := small i (by simp)
    have addOr : acc+2^(32*i+31) = acc ||| 2^(32*i+31) := by
      have hh := Nat.two_pow_add_eq_or_of_lt lt 1
      simpa only [Nat.mul_one,Nat.add_comm (2^(32*i+31)) acc,Nat.or_comm (2^(32*i+31)) acc] using hh
    let f := 1 <<< (32*i+31)
    have eqf : acc+f = acc ||| f := by simpa only [f,Nat.shiftLeft_eq,Nat.one_mul] using addOr
    have bound : ∀ j ∈ tail, acc+f < 2^(32*j+31) := by
      intro j hj
      have ij := (List.pairwise_cons.mp hl).1 j hj
      dsimp only [f]
      rw [Nat.shiftLeft_eq, Nat.one_mul]
      calc
        acc+2^(32*i+31) < 2^(32*i+31)+2^(32*i+31) := Nat.add_lt_add_right lt _
        _ = 2^((32*i+31)+1) := by rw [pow_succ 2 (32*i+31),Nat.mul_two]
        _ ≤ 2^(32*j+31) := Nat.pow_le_pow_right (by decide) (by omega)
    exact (ih (List.pairwise_cons.mp hl).2 (acc+f) bound).trans
      (congrArg (fun a => tail.foldl (fun v j => v ||| (1 <<< (32*j+31))) a) eqf)

theorem expected1_eq_legacy (N : ℕ) : expected1 N = legacyExpected N := by
  symm
  unfold expected1 legacyExpected
  apply orderedFlags
  · apply List.Pairwise.filter
    decide
  · intro i hi
    exact Nat.two_pow_pos _
#print axioms matchMask_eq_bandMask
#print axioms expected1_full
#print axioms expected1_eq_legacy
end PackedAntisigma
