import PackedComparison

/-! Closed formulas, truncation and offsets for base-2³² coefficient packing. -/
namespace AntisigmaPacked
open Finset

theorem pack_ext {l : ℕ} {f g : ℕ → ℕ} (h : ∀ i < l, f i = g i) : pack l f = pack l g := by
  induction l generalizing f g with
  | zero => rfl
  | succ l ih =>
    simp only [pack]
    rw [h 0 (by omega), ih (f:=fun j => f (j+1)) (g:=fun j => g (j+1)) (fun j hj => h (j+1) (by omega))]

theorem pack_split (d s : ℕ) (f : ℕ → ℕ) :
    pack (d+s) f = radix^d * pack s (fun i => f (i+d)) + pack d f := by
  induction d generalizing f with
  | zero => simp [pack]
  | succ d ih =>
    rw [show d+1+s = (d+s)+1 by omega]
    simp only [pack]
    rw [ih]
    simp only [Nat.add_assoc, pow_succ]
    ring

theorem pack_bound {l : ℕ} {f : ℕ → ℕ} (h : ∀ i < l, f i < radix) : pack l f < radix^l := by
  induction l generalizing f with
  | zero => simp [pack]
  | succ l ih =>
    have tail := ih (f:=fun j => f (j+1)) (fun j hj => h (j+1) (by omega))
    have hm := Nat.mul_le_mul_left radix (Nat.succ_le_of_lt tail)
    have h0 := h 0 (by omega)
    rw [pack, pow_succ, Nat.mul_comm (radix^l)]
    simpa only [Nat.mul_succ] using (show radix*pack l (fun j => f (j+1)) + f 0 < radix*(radix^l) by
      rw [Nat.mul_succ] at hm
      omega)

theorem pack_low (d s : ℕ) (f : ℕ → ℕ) (h : ∀ i < d, f i < radix) :
    pack (d+s) f % radix^d = pack d f := by
  rw [pack_split, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (pack_bound h)]

theorem pack_high (d s : ℕ) (f : ℕ → ℕ) (h : ∀ i < d, f i < radix) :
    pack (d+s) f / radix^d = pack s (fun i => f (i+d)) := by
  rw [pack_split, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt (pack_bound h), Nat.add_zero]

theorem pack_succ_high (l : ℕ) (f : ℕ → ℕ) :
    pack (l+1) f = pack l f + radix^l * f l := by
  rw [pack_split l 1]
  simp [pack,add_comm]

theorem pack_sum (l : ℕ) (f : ℕ → ℕ) :
    pack l f = ∑ i ∈ range l, radix^i * f i := by
  induction l with
  | zero => simp [pack]
  | succ l ih => rw [pack_succ_high, Finset.sum_range_succ, ih]

theorem pack_scale (l c : ℕ) (f : ℕ → ℕ) :
    pack l (fun i => c * f i) = c * pack l f := by
  induction l generalizing f with
  | zero => simp [pack]
  | succ l ih => simp only [pack]; rw [ih]; ring

def ones (l : ℕ) := pack l (fun _ => 1)
def ramp (l : ℕ) := pack l id

theorem ones_balance (l : ℕ) : (radix-1) * ones l + 1 = radix^l := by
  induction l with
  | zero => rfl
  | succ l ih =>
    have h : ones (l+1) = ones l + radix^l := by simp [ones,pack_succ_high]
    rw [h, Nat.mul_add, pow_succ]
    have e : radix-1+1 = radix := by decide
    nlinarith only [ih,congrArg (fun v : ℕ => v * radix^l) e]

theorem ones_fast (l : ℕ) : ones l = (radix^l - 1)/(radix-1) := by
  have h := ones_balance l
  have eq : radix^l - 1 = (radix-1)*ones l := by omega
  rw [eq,Nat.mul_div_cancel_left _ (by decide)]

theorem ramp_balance (l : ℕ) :
    (radix-1)*ramp l + ones l + radix^l = l*radix^l+1 := by
  induction l with
  | zero => rfl
  | succ l ih =>
    have o : ones (l+1) = ones l + radix^l := by simp [ones,pack_succ_high]
    have r : ramp (l+1) = ramp l + radix^l * l := by simp [ramp,pack_succ_high]
    rw [o,r,pow_succ]
    have e : radix-1+1 = radix := by decide
    nlinarith only [ih,congrArg (fun v : ℕ => v * (radix^l*l)) e]

theorem ramp_fast (l : ℕ) :
    ramp l = (l*radix^l + 1 - (ones l + radix^l))/(radix-1) := by
  have h := ramp_balance l
  have eq : l*radix^l+1-(ones l+radix^l) = (radix-1)*ramp l := by omega
  rw [eq,Nat.mul_div_cancel_left _ (by decide)]

end AntisigmaPacked
