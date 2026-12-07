import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic

/-! Detect equality in all 32-bit lanes with one arbitrary-precision comparison mask. -/
namespace AntisigmaPacked

abbrev radix : ℕ := 2^32
abbrev half : ℕ := 2^31

def pack : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | l+1, f => radix * pack l (fun j => f (j+1)) + f 0

theorem pack_add (l : ℕ) (f g : ℕ → ℕ) :
    pack l f + pack l g = pack l (fun j => f j + g j) := by
  induction l generalizing f g with
  | zero => rfl
  | succ l ih =>
    simp only [pack]
    rw [← ih]
    ring

private theorem xor_join {a b : ℕ} (ha : a < radix) (hb : b < radix) (c d : ℕ) :
    ((radix*c+a) ^^^ (radix*d+b)) = radix*(c ^^^ d)+(a ^^^ b) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor, Nat.testBit_two_pow_mul_add _ ha,
      Nat.testBit_two_pow_mul_add _ hb,
      Nat.testBit_two_pow_mul_add _ (Nat.xor_lt_two_pow ha hb)]
  split <;> simp [Nat.testBit_xor]

theorem pack_xor (l : ℕ) (f g : ℕ → ℕ)
    (hf : ∀ i < l, f i < radix) (hg : ∀ i < l, g i < radix) :
    (pack l f ^^^ pack l g) = pack l (fun i => f i ^^^ g i) := by
  induction l generalizing f g with
  | zero => simp [pack]
  | succ l ih =>
    simp only [pack]
    rw [xor_join (hf 0 (by omega)) (hg 0 (by omega))]
    rw [ih _ _ (fun i hi => hf (i+1) (by omega)) (fun i hi => hg (i+1) (by omega))]

theorem lane_bit {l i j : ℕ} (f : ℕ → ℕ) (h : ∀ a < l, f a < radix)
    (hi : i < l) (hj : j < 32) :
    (pack l f).testBit (32*i+j) = (f i).testBit j := by
  induction l generalizing i f with
  | zero => omega
  | succ l ih =>
    rw [pack, Nat.testBit_two_pow_mul_add _ (h 0 (by omega))]
    cases i with
    | zero => simp [hj]
    | succ i =>
      simp only [if_neg (show ¬32*(i+1)+j<32 by omega)]
      rw [show 32*(i+1)+j-32 = 32*i+j by omega]
      exact ih _ (fun a ha => h (a+1) (by omega)) (by omega)

def equalityMask (l u v : ℕ) : ℕ :=
  let top := pack l (fun _ => half)
  let low := pack l (fun _ => half-1)
  top ^^^ (((u ^^^ v) + low) &&& top)

theorem compare_lanes {l i : ℕ} (f g : ℕ → ℕ)
    (hf : ∀ a < l, f a < half) (hg : ∀ a < l, g a < half) (hi : i < l) :
    (equalityMask l (pack l f) (pack l g)).testBit (32*i+31) = decide (f i = g i) := by
  have hr : half < radix := by decide
  have hb (a) (ha : a < l) : (f a ^^^ g a) < half := Nat.xor_lt_two_pow (hf a ha) (hg a ha)
  have cap (a) (ha : a < l) : (f a ^^^ g a) + (half-1) < radix := by
    have := hb a ha
    norm_num [half,radix] at this ⊢
    omega
  simp only [equalityMask]
  rw [pack_xor _ _ _ (fun a ha => (hf a ha).trans hr) (fun a ha => (hg a ha).trans hr),
      pack_add, Nat.testBit_xor, Nat.testBit_and,
      lane_bit _ (fun _ _ => hr) hi (by decide : 31 < 32),
      lane_bit _ cap hi (by decide : 31 < 32)]
  have high : half.testBit 31 = true := by decide
  rw [high]
  by_cases eq : f i = g i
  · simp [eq, show (half-1).testBit 31 = false by decide]
  · have nz : f i ^^^ g i ≠ 0 := by
      intro hz
      have he := congrArg (fun z : ℕ => z ^^^ g i) hz
      apply eq
      simpa [Nat.xor_assoc] using he
    have hh : half ≤ (f i ^^^ g i) + (half-1) := by
      have hp : 1 ≤ (f i ^^^ g i) := Nat.pos_of_ne_zero nz
      change 2147483648 ≤ (f i ^^^ g i) + 2147483647
      omega
    have bit := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (i := 31) hh (cap i hi)
    simp [bit,eq]
end AntisigmaPacked
