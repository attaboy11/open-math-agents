import Std

/-!
# Carry-free overlaps of shifted integers
An AI-assisted Lean 4 formalization for attaboy11 in connection with Erdős #396.
See the accompanying README for scope, examples and mathematical references.
-/

/-! Exact finite counts for two integers whose low digits satisfy a common bound. -/

namespace CarryCorrelation

/-- Sum of `f x` over `0 ≤ x < n`. -/
def sumRange : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumRange n f + f n

theorem sumRange_congr {n : Nat} {f g : Nat → Nat}
    (same : ∀ x < n, f x = g x) : sumRange n f = sumRange n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumRange]
    rw [ih (fun x hx => same x (by omega)), same n (by omega)]

theorem sumRange_zero (n : Nat) : sumRange n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumRange, ih]

theorem sumRange_add (n : Nat) (f g : Nat → Nat) :
    sumRange n (fun x => f x + g x) = sumRange n f + sumRange n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumRange, ih]; omega

private theorem appendRange (n m : Nat) (f : Nat → Nat) :
    sumRange (n + m) f = sumRange n f + sumRange m (fun r => f (n + r)) := by
  induction m with
  | zero => simp [sumRange]
  | succ m ih =>
    change sumRange (n+m) f + f (n+m) =
      sumRange n f + (sumRange m (fun r => f (n+r)) + f (n+m))
    rw [ih, Nat.add_assoc]

/-- Split a sum on `[0,b*n)` by its residue modulo `b`. -/
theorem sumRange_blocks (b n : Nat) (f : Nat → Nat) :
    sumRange (b*n) f =
      sumRange b (fun r => sumRange n (fun q => f (b*q+r))) := by
  induction n with
  | zero => simp [sumRange, sumRange_zero]
  | succ n ih =>
    rw [Nat.mul_succ, appendRange, ih]
    exact (sumRange_add b (fun r => sumRange n (fun q => f (b*q+r)))
      (fun r => f (b*n+r))).symm

/-- Check exactly the low `d` base-`b` digits of `x`. -/
def good (b h : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | d + 1, x => decide (x % b ≤ h) && good b h d (x / b)

/-- Count the residues `x` in one full period such that both `x` and `x+t` pass. -/
def pairCount (b h d t : Nat) : Nat :=
  sumRange (b^d) (fun x => if good b h d x && good b h d (x+t) then 1 else 0)

@[simp] theorem pairCount_zero (b h t : Nat) : pairCount b h 0 t = 1 := by
  simp [pairCount, good, sumRange]

/-- The quotient shift includes the carry from adding `t` to the low digit `r`. -/
theorem pairCount_succ (b h d t : Nat) (hb : 0 < b) :
    pairCount b h (d+1) t =
      sumRange b (fun r => if r ≤ h ∧ (r+t) % b ≤ h
        then pairCount b h d ((r+t) / b) else 0) := by
  unfold pairCount
  rw [Nat.pow_succ, Nat.mul_comm (b^d) b, sumRange_blocks]
  apply sumRange_congr
  intro r hr
  simp only [good, Nat.add_assoc, Nat.mul_add_mod, Nat.mul_add_div hb,
    Nat.mod_eq_of_lt hr, Nat.div_eq_of_lt hr, Nat.add_zero]
  by_cases h₁ : r ≤ h <;> by_cases h₂ : (r+t) % b ≤ h <;>
    simp [h₁, h₂, sumRange_zero]

/-- Discarding digits above position `d-1` makes `b^d` a period. -/
theorem good_add_period (b h d x k : Nat) (hb : 0 < b) :
    good b h d (x + b^d*k) = good b h d x := by
  induction d generalizing x with
  | zero => rfl
  | succ d ih =>
    rw [Nat.pow_succ, Nat.mul_comm (b^d) b, Nat.mul_assoc]
    simp only [good, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hb, ih]

/-- Only the residue of the shift modulo the period matters. -/
theorem pairCount_mod (b h d t : Nat) (hb : 0 < b) :
    pairCount b h d (t % b^d) = pairCount b h d t := by
  apply sumRange_congr
  intro x _
  have split : x+t = (x+t % b^d) + b^d*(t / b^d) := by
    rw [Nat.add_assoc, Nat.mod_add_div]
  rw [split, good_add_period b h d _ _ hb]

end CarryCorrelation

namespace CarryCorrelation

/-- Number of possible low digits when adding an offset with low digit `r`. -/
def digitWeight (h r : Nat) : Nat :=
  if r ≤ h then h + 1 - r else r - h

/-- Every admissible low digit produces this same outgoing carry. -/
def digitCarry (h r : Nat) : Nat :=
  if r ≤ h then 0 else 1

/-- Source digits from zero to `h` whose translate is also in the lower half. -/
def goodDigits (h r : Nat) : List Nat :=
  (List.range (h+1)).filter fun x => decide ((x+r) % (2*h+1) ≤ h)

theorem mem_goodDigits {h r x : Nat} :
    x ∈ goodDigits h r ↔ x ≤ h ∧ (x+r) % (2*h+1) ≤ h := by
  simp [goodDigits, List.mem_range, Nat.lt_succ_iff]

private theorem wrapped_mod {h r x : Nat} (hx : x ≤ h)
    (hr : r ≤ 2*h+1) (hw : 2*h+1 ≤ x+r) :
    (x+r) % (2*h+1) = x+r-(2*h+1) := by
  rw [Nat.mod_eq_sub_mod hw, Nat.mod_eq_of_lt (by omega)]

theorem goodDigits_carry {h r x : Nat} (hr : r ≤ 2*h+1) (hx : x ∈ goodDigits h r) :
    (x+r) / (2*h+1) = digitCarry h r := by
  obtain ⟨hx, hy⟩ := mem_goodDigits.mp hx
  by_cases lo : r ≤ h
  · simp [digitCarry, lo, Nat.div_eq_of_lt (show x+r < 2*h+1 by omega)]
  · have wrap : 2*h+1 ≤ x+r := by
      apply Classical.byContradiction
      intro small
      rw [Nat.mod_eq_of_lt (by omega)] at hy
      omega
    have ht : x+r-(2*h+1) < 2*h+1 := by omega
    calc
      (x+r)/(2*h+1) = ((x+r-(2*h+1))+(2*h+1))/(2*h+1) := by congr 1; omega
      _ = digitCarry h r := by rw [Nat.add_div_right _ (by omega), Nat.div_eq_of_lt ht]; simp [digitCarry, lo]

/-- Counting an initial segment inside the standard enumeration of digits. -/
private theorem count_lt (n c : Nat) :
    ((List.range n).filter fun x => decide (x < c)).length = min n c := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih]
    by_cases hn : n < c
    · simp [hn]; omega
    · simp [hn]; omega

/-- Counting a terminal segment inside the standard enumeration of digits. -/
private theorem count_ge (n c : Nat) :
    ((List.range n).filter fun x => decide (c ≤ x)).length = n-c := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih]
    by_cases hn : c ≤ n
    · simp [hn]; omega
    · simp [hn]; omega

/-- The endpoint `r = 2*h+1` covers a maximal offset digit plus an incoming carry. -/
theorem goodDigits_length {h r : Nat} (hr : r ≤ 2*h+1) :
    (goodDigits h r).length = digitWeight h r := by
  by_cases lo : r ≤ h
  · have same : goodDigits h r = (List.range (h+1)).filter (fun x => decide (x < h+1-r)) := by
      apply List.filter_congr
      intro x hx
      have hx' := List.mem_range.mp hx
      rw [Nat.mod_eq_of_lt (by omega)]
      simp only [decide_eq_decide]; omega
    rw [same, count_lt]
    simp [digitWeight, lo]
  · have same : goodDigits h r = (List.range (h+1)).filter (fun x => decide (2*h+1-r ≤ x)) := by
      apply List.filter_congr
      intro x hx
      have hx' := List.mem_range.mp hx
      by_cases wrap : 2*h+1 ≤ x+r
      · rw [wrapped_mod (by omega) hr wrap]
        simp only [decide_eq_decide]; omega
      · rw [Nat.mod_eq_of_lt (by omega)]
        simp only [decide_eq_decide]; omega
    rw [same, count_ge]
    simp [digitWeight, lo]
    omega

end CarryCorrelation

namespace CarryCorrelation

private theorem sumRange_of_filter (n c : Nat) (f : Nat → Bool) :
    sumRange n (fun x => if f x then c else 0) =
      ((List.range n).filter f).length * c := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih =>
    simp only [sumRange, List.range_succ, List.filter_append, List.length_append, ih]
    cases hf : f n <;> simp [hf, Nat.add_mul]

private theorem filter_lower_half (h r n : Nat) (hn : h+1 ≤ n) :
    ((List.range n).filter (fun x => decide (x ≤ h ∧ (x+r)%(2*h+1)≤h))) = goodDigits h r := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction k with
  | zero =>
    simp only [Nat.add_zero]
    apply List.filter_congr
    intro x hx
    have hx' : x ≤ h := by have := List.mem_range.mp hx; omega
    simp [hx']
  | succ k ih =>
    change (List.range (h+1+k).succ).filter _ = _
    rw [List.range_succ, List.filter_append, ih]
    simp [show ¬ h+1+k ≤ h by omega]

/-- A constant contribution on admissible low digits summed across the full radix. -/
theorem weighted_digit_count (h r c : Nat) (hr : r ≤ 2*h+1) :
    sumRange (2*h+1) (fun x => if x ≤ h ∧ (x+r)%(2*h+1)≤h then c else 0) =
      digitWeight h r * c := by
  let f := fun x => decide (x ≤ h ∧ (x+r)%(2*h+1)≤h)
  have eqn := sumRange_of_filter (2*h+1) c f
  dsimp only [f] at eqn
  rw [filter_lower_half h r (2*h+1) (by omega), goodDigits_length hr] at eqn
  simpa using eqn

end CarryCorrelation

namespace CarryCorrelation

/-- The overlap across an entire radix period is one low-digit weight times
    the overlap in the shorter period, including the outgoing carry. -/
theorem pairCount_balanced_step (h d t : Nat) :
    pairCount (2*h+1) h (d+1) t =
      digitWeight h (t%(2*h+1)) *
        pairCount (2*h+1) h d (t/(2*h+1) + digitCarry h (t%(2*h+1))) := by
  let b := 2*h+1
  let r := t%b
  have pos : 0 < b := by dsimp [b]; omega
  have hr : r < b := Nat.mod_lt _ pos
  let upper := t/b + digitCarry h r
  change pairCount b h (d+1) t = digitWeight h r * pairCount b h d upper
  rw [pairCount_succ b h d t pos, ← weighted_digit_count h r (pairCount b h d upper) (Nat.le_of_lt hr)]
  apply sumRange_congr
  intro x _
  have split : t = b*(t/b)+r := (Nat.div_add_mod t b).symm
  have hm : (x+t)%b = (x+r)%b := by
    conv => lhs; rw [split, show x+(b*(t/b)+r) = b*(t/b)+(x+r) by omega, Nat.mul_add_mod]
  change (if x ≤ h ∧ (x+t)%b ≤ h then _ else _) = (if x ≤ h ∧ (x+r)%b ≤ h then _ else _)
  rw [hm]
  split
  next ok =>
    congr 1
    have lc := goodDigits_carry (h:=h) (r:=r) (Nat.le_of_lt hr) (mem_goodDigits.mpr ok)
    calc
      (x+t)/b = (b*(t/b)+(x+r))/b := by congr 1; omega
      _ = upper := by rw [Nat.mul_add_div pos, lc]
  next => rfl

/-- Score a shift one digit at a time. The quotient receives the carry when
    its low digit represents a negative balanced digit. -/
def balancedProduct (h : Nat) : Nat → Nat → Nat
  | 0, _ => 1
  | d+1, t =>
    let b := 2*h+1
    let r := t%b
    digitWeight h r * balancedProduct h d (t/b + digitCarry h r)

theorem pairCount_eq_balancedProduct (h d t : Nat) :
    pairCount (2*h+1) h d t = balancedProduct h d t := by
  induction d generalizing t with
  | zero => simp [balancedProduct]
  | succ d ih => rw [pairCount_balanced_step, balancedProduct, ih]

end CarryCorrelation

namespace CarryCorrelation

private theorem sumRange_mul_left (n c : Nat) (f : Nat → Nat) :
    sumRange n (fun x => c * f x) = c * sumRange n f := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih => simp [sumRange, ih, Nat.mul_add]

private theorem sumRange_mul_right (n c : Nat) (f : Nat → Nat) :
    sumRange n (fun x => f x * c) = sumRange n f * c := by
  simpa only [Nat.mul_comm c] using sumRange_mul_left n c f

private theorem shift_one (n : Nat) (f : Nat → Nat) :
    sumRange n (fun q => f (q+1)) + f 0 = sumRange n f + f n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumRange]; omega

private theorem moment_shift (b h d m c : Nat) (hb : 0 < b) (hc : c = 0 ∨ c = 1) :
    sumRange (b^d) (fun q => pairCount b h d (q+c) ^ m) =
      sumRange (b^d) (fun q => pairCount b h d q ^ m) := by
  rcases hc with rfl | rfl
  · rfl
  have endpoints := pairCount_mod b h d (b^d) hb
  rw [Nat.mod_self] at endpoints
  have same := shift_one (b^d) (fun q => pairCount b h d q ^ m)
  simp only [← endpoints] at same
  omega

/-- The digit recurrence implies exact factorization of every natural moment
over a complete period, including the second moment (additive energy). -/
theorem pairCount_moments (h d m : Nat) :
    sumRange ((2*h+1)^d) (fun t => pairCount (2*h+1) h d t ^ m) =
      (sumRange (2*h+1) (fun r => digitWeight h r ^ m)) ^ d := by
  let b := 2*h+1
  have positive : 0 < b := by dsimp [b]; omega
  change sumRange (b^d) (fun t => pairCount b h d t ^ m) =
    (sumRange b (fun r => digitWeight h r ^ m)) ^ d
  induction d with
  | zero => simp [sumRange, pairCount_zero]
  | succ d ih =>
    rw [Nat.pow_succ b, Nat.mul_comm (b^d) b, sumRange_blocks]
    calc
      _ = sumRange b (fun r => digitWeight h r ^ m *
            sumRange (b^d) (fun q => pairCount b h d q ^ m)) := by
        apply sumRange_congr
        intro r hr
        have collapse (q : Nat) :
            pairCount b h (d+1) (b*q+r) =
              digitWeight h r * pairCount b h d (q+digitCarry h r) := by
          have digit := pairCount_balanced_step h d (b*q+r)
          change pairCount b h (d+1) (b*q+r) =
            digitWeight h ((b*q+r)%b) *
            pairCount b h d ((b*q+r)/b+digitCarry h ((b*q+r)%b)) at digit
          simpa only [Nat.mul_add_mod, Nat.mod_eq_of_lt hr, Nat.mul_add_div positive,
            Nat.div_eq_of_lt hr, Nat.add_zero] using digit
        simp only [collapse, Nat.mul_pow]
        rw [sumRange_mul_left, moment_shift b h d m _ positive]
        by_cases low : r ≤ h <;> simp [digitCarry, low]
      _ = _ := by rw [sumRange_mul_right, ih, Nat.pow_succ, Nat.mul_comm]

/-- Full-period second moments in the three bases from Erdős problem 396. -/
theorem energy_three_five_seven (d : Nat) :
    sumRange (3^d) (fun t => pairCount 3 1 d t ^ 2) = 6^d ∧
    sumRange (5^d) (fun t => pairCount 5 2 d t ^ 2) = 19^d ∧
    sumRange (7^d) (fun t => pairCount 7 3 d t ^ 2) = 44^d :=
  ⟨pairCount_moments 1 d 2, pairCount_moments 2 d 2, pairCount_moments 3 d 2⟩

end CarryCorrelation

namespace CarryCorrelation

private theorem append_low_digit {b m x : Nat} (hb : 0 < b) (low : 2*(x%b) < b) :
    2*(x % (b*m)) < b*m ↔ 2*((x/b)%m) < m := by
  rw [Nat.mod_mul]
  let r := x%b
  let t := x/b%m
  change 2*(r + b*t) < b*m ↔ 2*t < m
  have split : 2*(r+b*t) = b*(2*t)+2*r := by grind
  rw [split]
  constructor
  · intro hn
    apply (Nat.mul_lt_mul_left hb).mp
    omega
  · intro ht
    have scaled := Nat.mul_le_mul_left b (show 2*t+1 ≤ m by omega)
    rw [Nat.mul_add, Nat.mul_one] at scaled
    change 2*r < b at low
    omega

/-- Validity of all low digits is equivalent to the vanishing of every
doubling carry out of the initial blocks of lengths one through `d`. -/
theorem good_iff_low_residues (h d x : Nat) :
    good (2*h+1) h d x = true ↔
      ∀ j, 1 ≤ j → j ≤ d → 2 * (x % (2*h+1)^j) < (2*h+1)^j := by
  let b := 2*h+1
  change good b h d x = true ↔ ∀ j, 1 ≤ j → j ≤ d → 2*(x % b^j) < b^j
  have hb : 0 < b := by dsimp [b]; omega
  induction d generalizing x with
  | zero => simp [good]; omega
  | succ d ih =>
    simp only [good, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨lo, tail⟩ j hj hjd
      have low : 2*(x%b)<b := by dsimp [b] at *; omega
      cases j with
      | zero => omega
      | succ i =>
        cases i with
        | zero => simpa using low
        | succ k =>
          rw [Nat.pow_succ, Nat.mul_comm (b^_) b, append_low_digit hb low]
          exact (ih (x/b)).mp tail (k+1) (by omega) (by omega)
    · intro all
      have low : 2*(x%b)<b := by simpa using all 1 (by omega) (by omega)
      refine ⟨by dsimp [b] at *; omega, (ih (x/b)).mpr ?_⟩
      intro j hj hjd
      have lifted := all (j+1) (by omega) (by omega)
      rw [Nat.pow_succ, Nat.mul_comm (b^_) b, append_low_digit hb low] at lifted
      exact lifted

/-- The floor expression for a single doubling carry, without subtraction. -/
theorem doubling_floor_eq_iff (x m : Nat) (hm : 0 < m) :
    (2*x)/m = 2*(x/m) ↔ 2*(x%m) < m := by
  have split : 2*x = m*(2*(x/m)) + 2*(x%m) := by
    calc
      2*x = 2*(x%m + m*(x/m)) := by rw [Nat.mod_add_div]
      _ = _ := by grind
  rw [split, Nat.mul_add_div hm]
  have zer : (2*(x%m))/m = 0 ↔ 2*(x%m) < m := Nat.div_eq_zero_iff_lt hm
  omega

/-- The standard floor terms in the valuation of a central binomial
coefficient all vanish up to exponent `d` precisely for the admitted digits. -/
theorem good_iff_zero_floor_carries (h d x : Nat) :
    good (2*h+1) h d x = true ↔
      ∀ j, 1 ≤ j → j ≤ d →
        (2*x)/(2*h+1)^j = 2*(x/(2*h+1)^j) := by
  rw [good_iff_low_residues]
  apply forall_congr'; intro j
  have hm : 0 < (2*h+1)^j := Nat.pow_pos (by omega)
  rw [doubling_floor_eq_iff x _ hm]


/-- If the leading digit is at most `h`, no higher doubling carry can occur.
This includes both arguments of the pair count for a shift below one period
when the base is at least three. -/
theorem good_iff_all_floor_carries (h d x : Nat)
    (bounded : x < (h+1)*(2*h+1)^d) :
    good (2*h+1) h d x = true ↔ ∀ j, 1 ≤ j →
      (2*x)/(2*h+1)^j = 2*(x/(2*h+1)^j) := by
  let b := 2*h+1
  have hb : 0 < b := by dsimp [b]; omega
  have hp : 0 < b^d := Nat.pow_pos hb
  change x < (h+1)*b^d at bounded
  constructor
  · intro valid j hj
    by_cases inRange : j ≤ d
    · exact (good_iff_zero_floor_carries h d x).mp valid j hj inRange
    have lo : 2*(x%b^d) < b^d := by
      by_cases zero : d = 0
      · simp [zero]; omega
      · exact (good_iff_low_residues h d x).mp valid d (by omega) (by omega)
    have qsmall : x/b^d ≤ h := by
      have := (Nat.div_lt_iff_lt_mul hp).mpr bounded
      omega
    have scaled := Nat.mul_le_mul_left (b^d) qsmall
    have ceil : 2*x < b^(d+1) := by
      calc
        2*x = 2*(x%b^d + b^d*(x/b^d)) := by rw [Nat.mod_add_div]
        _ = 2*(x%b^d) + 2*(b^d*(x/b^d)) := by rw [Nat.mul_add]
        _ < b^d + 2*(b^d*h) := by omega
        _ = b^(d+1) := by rw [Nat.pow_succ]; dsimp [b]; grind
    have small : 2*x < b^j :=
      Nat.lt_of_lt_of_le ceil (Nat.pow_le_pow_right hb (by omega))
    change (2*x)/b^j = 2*(x/b^j)
    rw [Nat.div_eq_of_lt small, Nat.div_eq_of_lt (show x < b^j by omega)]
  · intro eqn
    exact (good_iff_zero_floor_carries h d x).mpr (fun j hj _ => eqn j hj)

end CarryCorrelation

namespace CarryCorrelation

/-- The inclusive endpoints contributed by one shift residue. -/
def shiftLower (h r : Nat) : Nat := if r ≤ h then 0 else 2*h+1-r
def shiftUpper (h r : Nat) : Nat := if r ≤ h then h-r else h

def commonLower (h : Nat) : List Nat → Nat
  | [] => 0
  | r :: rs => max (shiftLower h r) (commonLower h rs)

def commonUpper (h : Nat) : List Nat → Nat
  | [] => h
  | r :: rs => min (shiftUpper h r) (commonUpper h rs)

/-- Natural subtraction assigns zero weight to a disjoint intersection. -/
def multiWeight (h : Nat) (rs : List Nat) : Nat := commonUpper h rs + 1 - commonLower h rs

/-- `x` and all its translates belong to the lower half of the digit range. -/
def multiAllowed (h : Nat) (rs : List Nat) (x : Nat) : Prop :=
  x ≤ h ∧ ∀ r ∈ rs, (x+r) % (2*h+1) ≤ h

instance (h : Nat) (rs : List Nat) (x : Nat) : Decidable (multiAllowed h rs x) := by
  unfold multiAllowed
  infer_instance

private theorem shift_range {h r x : Nat} (hr : r ≤ 2*h+1) (hx : x ≤ h) :
    (x+r) % (2*h+1) ≤ h ↔ shiftLower h r ≤ x ∧ x ≤ shiftUpper h r := by
  by_cases small : r ≤ h
  · rw [Nat.mod_eq_of_lt (show x+r < 2*h+1 by omega)]
    simp [shiftLower, shiftUpper, small]
    omega
  · simp only [shiftLower, shiftUpper, small, if_false]
    by_cases wrap : 2*h+1 ≤ x+r
    · rw [Nat.mod_eq_sub_mod wrap, Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [Nat.mod_eq_of_lt (by omega)]
      omega

/-- Admissible digits form a single interval, allowing the lower bound to exceed the upper. -/
theorem multiAllowed_iff_interval (h x : Nat) (rs : List Nat)
    (hr : ∀ r ∈ rs, r ≤ 2*h+1) :
    multiAllowed h rs x ↔ commonLower h rs ≤ x ∧ x ≤ commonUpper h rs := by
  induction rs with
  | nil => simp [multiAllowed, commonLower, commonUpper]
  | cons r rs ih =>
    have hr' := hr r (by simp)
    have tail := ih (fun z hz => hr z (by simp [hz]))
    constructor
    · intro all
      have ⟨hx, hq⟩ := all
      have rfit := (shift_range hr' hx).mp (hq r (by simp))
      have ⟨low, up⟩ := tail.mp ⟨hx, fun z hz => hq z (by simp [hz])⟩
      simp only [commonLower, commonUpper]
      omega
    · intro pair
      simp only [commonLower, commonUpper] at pair
      have ⟨hx, hq⟩ := tail.mpr ⟨by omega, by omega⟩
      refine ⟨hx, ?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with hzr | hzs
      · subst z
        exact (shift_range hr' hx).mpr ⟨by omega, by omega⟩
      · exact hq z hzs

private theorem interval_sum (n lo hi c : Nat) :
    sumRange n (fun x => if lo ≤ x ∧ x ≤ hi then c else 0) =
      (min n (hi+1) - lo) * c := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih =>
    rw [sumRange, ih]
    by_cases inside : lo ≤ n ∧ n ≤ hi
    · rw [if_pos inside, show min (n+1) (hi+1) - lo = (min n (hi+1) - lo)+1 by omega,
        Nat.add_mul, Nat.one_mul]
    · rw [if_neg inside, Nat.add_zero, show min (n+1) (hi+1)-lo = min n (hi+1)-lo by omega]

private theorem upper_le (h : Nat) (rs : List Nat) : commonUpper h rs ≤ h := by
  cases rs with
  | nil => simp [commonUpper]
  | cons r rs =>
    simp only [commonUpper]
    have : shiftUpper h r ≤ h := by unfold shiftUpper; split <;> omega
    omega

/-- Weighted count of admissible source digits across the full radix. -/
theorem weighted_multi_digit_count (h : Nat) (rs : List Nat) (c : Nat)
    (hr : ∀ r ∈ rs, r ≤ 2*h+1) :
    sumRange (2*h+1) (fun x => if multiAllowed h rs x then c else 0) = multiWeight h rs*c := by
  calc
    _ = sumRange (2*h+1)
        (fun x => if commonLower h rs ≤ x ∧ x ≤ commonUpper h rs then c else 0) := by
      apply sumRange_congr
      intro x _
      simp only [multiAllowed_iff_interval h x rs hr]
    _ = _ := by
      rw [interval_sum, Nat.min_eq_right (show commonUpper h rs + 1 ≤ 2*h+1 by
        have := upper_le h rs; omega)]
      rfl

end CarryCorrelation

namespace CarryCorrelation

/-- Number of residues whose low digits stay in the allowed range at the
    starting point and at every supplied translate. -/
def multiCount (b h d : Nat) (shifts : List Nat) : Nat :=
  sumRange (b^d) (fun x =>
    if good b h d x && shifts.all (fun t => good b h d (x+t)) then 1 else 0)

@[simp] theorem multiCount_zero (b h : Nat) (shifts : List Nat) :
    multiCount b h 0 shifts = 1 := by
  simp [multiCount, good, sumRange]

/-- Separating the low digit leaves precisely the translated quotient tests. -/
private theorem all_split (b h d q r : Nat) (shifts : List Nat) (hb : 0 < b) :
    shifts.all (fun t => good b h (d+1) (b*q+r+t)) =
      (shifts.all (fun t => decide ((r+t)%b ≤ h)) &&
       shifts.all (fun t => good b h d (q+(r+t)/b))) := by
  induction shifts with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.all_cons]
    rw [ih]
    simp only [good, Nat.add_assoc, Nat.mul_add_mod, Nat.mul_add_div hb]
    ac_rfl

/-- An exact block recurrence at any positive base and for any digit bound. -/
theorem multiCount_succ (b h d : Nat) (shifts : List Nat) (hb : 0 < b) :
    multiCount b h (d+1) shifts =
      sumRange b (fun r => if r ≤ h ∧ shifts.all (fun t => decide ((r+t)%b ≤ h)) then
        multiCount b h d (shifts.map (fun t => (r+t)/b)) else 0) := by
  unfold multiCount
  rw [Nat.pow_succ, Nat.mul_comm (b^d) b, sumRange_blocks]
  apply sumRange_congr
  intro r hr
  simp only [all_split b h d _ r shifts hb]
  simp only [good, Nat.mul_add_mod, Nat.mul_add_div hb,
    Nat.mod_eq_of_lt hr, Nat.div_eq_of_lt hr, Nat.add_zero, List.all_map, Function.comp_def]
  by_cases lo : r ≤ h <;> cases htest : (shifts.all fun t => decide ((r+t)%b ≤ h)) <;>
    simp [lo, sumRange_zero]

@[simp] theorem multiCount_singleton (b h d t : Nat) :
    multiCount b h d [t] = pairCount b h d t := by
  simp [multiCount, pairCount]

/-- At an odd radix the admissible source digits determine the full outgoing
    carry vector, so summing over the source digit factors out one joint weight. -/
theorem multiCount_balanced_step (h d : Nat) (shifts : List Nat) :
    multiCount (2*h+1) h (d+1) shifts =
      multiWeight h (shifts.map (fun t => t%(2*h+1))) *
        multiCount (2*h+1) h d
          (shifts.map (fun t => t/(2*h+1) + digitCarry h (t%(2*h+1)))) := by
  let b := 2*h+1
  have pos : 0 < b := by dsimp [b]; omega
  let rs := shifts.map (fun t => t%b)
  let upper := shifts.map (fun t => t/b + digitCarry h (t%b))
  have small : ∀ r ∈ rs, r ≤ b := by
    intro r hr
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hr
    exact Nat.le_of_lt (Nat.mod_lt _ pos)
  change multiCount b h (d+1) shifts = multiWeight h rs * multiCount b h d upper
  rw [multiCount_succ b h d shifts pos, ← weighted_multi_digit_count h rs (multiCount b h d upper) small]
  apply sumRange_congr
  intro x _
  have valid : multiAllowed h rs x ↔ x ≤ h ∧ shifts.all (fun t => decide ((x+t)%b ≤ h)) := by
    simp [multiAllowed, rs, b]
  simp only [valid]
  split
  next ok =>
    congr 1
    apply List.map_congr_left
    intro t ht
    have inlet : x ≤ h ∧ (x+(t%b))%b ≤ h :=
      ⟨ok.1, by simpa using (of_decide_eq_true ((List.all_eq_true.mp ok.2) t ht))⟩
    have carry := goodDigits_carry (h:=h) (r:=t%b) (Nat.le_of_lt (Nat.mod_lt _ pos))
      (mem_goodDigits.mpr inlet)
    calc
      (x+t)/b = (b*(t/b)+(x+t%b))/b := by congr 1; have := Nat.div_add_mod t b; omega
      _ = _ := by rw [Nat.mul_add_div pos, carry]
  next => rfl

/-- Exact evaluation by successive low-digit intersections and carries. -/
def multiProduct (h : Nat) : Nat → List Nat → Nat
  | 0, _ => 1
  | d+1, shifts =>
    let b := 2*h+1
    multiWeight h (shifts.map (fun t => t%b)) *
      multiProduct h d (shifts.map (fun t => t/b + digitCarry h (t%b)))

theorem multiCount_eq_product (h d : Nat) (shifts : List Nat) :
    multiCount (2*h+1) h d shifts = multiProduct h d shifts := by
  induction d generalizing shifts with
  | zero => simp [multiProduct]
  | succ d ih => rw [multiCount_balanced_step, multiProduct, ih]

/-- With no translates there are h+1 choices independently at each digit. -/
@[simp] theorem multiCount_empty (h d : Nat) :
    multiCount (2*h+1) h d [] = (h+1)^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [multiCount_balanced_step]
    simp only [List.map_nil, multiWeight, commonUpper, commonLower, Nat.sub_zero, ih, Nat.pow_succ]
    exact Nat.mul_comm _ _

end CarryCorrelation

namespace CarryCorrelation

private theorem lower_le_iff (h z : Nat) (rs : List Nat) :
    commonLower h rs ≤ z ↔ ∀ r ∈ rs, shiftLower h r ≤ z := by
  induction rs with
  | nil => simp [commonLower]
  | cons r rs ih => simp [commonLower, Nat.max_le, ih]

private theorem le_upper_iff (h z : Nat) (rs : List Nat) :
    z ≤ commonUpper h rs ↔ z ≤ h ∧ ∀ r ∈ rs, z ≤ shiftUpper h r := by
  induction rs with
  | nil => simp [commonUpper]
  | cons r rs ih => simp [commonUpper, Nat.le_min, ih]; grind

/-- A positive digit intersection fails exactly when a small offset and a
large offset are too close across the digit midpoint. -/
theorem multiWeight_pos_iff (h : Nat) (rs : List Nat) :
    0 < multiWeight h rs ↔
      ∀ s ∈ rs, ∀ r ∈ rs, s ≤ h → h < r → h+1+s ≤ r := by
  unfold multiWeight
  have pos : 0 < commonUpper h rs + 1 - commonLower h rs ↔
      commonLower h rs ≤ commonUpper h rs := by omega
  rw [pos, le_upper_iff, lower_le_iff]
  constructor
  · rintro ⟨_, hpair⟩ s hs r hr small large
    have bound := (lower_le_iff h (shiftUpper h s) rs).mp (hpair s hs) r hr
    simp only [shiftUpper, shiftLower, small, if_true, if_neg (show ¬r ≤ h by omega)] at bound
    omega
  · intro separated
    constructor
    · intro r _
      unfold shiftLower
      split <;> omega
    · intro s hs
      apply (lower_le_iff h (shiftUpper h s) rs).mpr
      intro r hr
      unfold shiftLower shiftUpper
      split <;> split <;> try omega
      have := separated s hs r hr (by omega) (by omega)
      omega

end CarryCorrelation

namespace CarryCorrelation

private theorem window_low (h w x : Nat) (hh : 1 ≤ h) :
    (x ≤ h ∧ (List.range (w+1)).all (fun t => decide ((x+t) % (2*h+1) ≤ h))) ↔ x+w ≤ h := by
  constructor
  · rintro ⟨small, allowed⟩
    apply Classical.byContradiction
    intro long
    let t := h+1-x
    have ht : t ∈ List.range (w+1) := List.mem_range.mpr (by dsimp [t]; omega)
    have fails := of_decide_eq_true ((List.all_eq_true.mp allowed) t ht)
    rw [show x+t=h+1 by dsimp [t]; omega, Nat.mod_eq_of_lt (by omega)] at fails
    omega
  · intro fits
    refine ⟨by omega, List.all_eq_true.mpr ?_⟩
    intro t ht
    have bounded := List.mem_range.mp ht
    simp [Nat.mod_eq_of_lt (show x+t < 2*h+1 by omega), show x+t ≤ h by omega]

private theorem zero_offsets (b h d : Nat) (ts : List Nat) (hz : ∀ t ∈ ts, t=0) :
    multiCount b h d ts = multiCount b h d [] := by
  apply sumRange_congr
  intro x _
  cases hx : good b h d x
  · simp
  · have all : ts.all (fun t => good b h d (x+t)) := by
      apply List.all_eq_true.mpr
      intro t ht
      simpa [hz t ht] using hx
    simp [all]

private theorem prefix_count (n k c : Nat) :
    sumRange n (fun x => if x < k then c else 0) = min n k*c := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih =>
    rw [sumRange, ih]
    by_cases h : n < k
    · rw [if_pos h, show min (n+1) k = min n k+1 by omega, Nat.add_mul, Nat.one_mul]
    · rw [if_neg h, show min (n+1) k = min n k by omega, Nat.add_zero]

/-- Counts full consecutive windows of any width. Width `w` means the
`w+1` starts `x,x+1,…,x+w`. Natural subtraction handles impossible widths. -/
theorem multiCount_consecutive (h d w : Nat) (hh : 1 ≤ h) :
    multiCount (2*h+1) h (d+1) (List.range (w+1)) = (h+1-w)*(h+1)^d := by
  let b := 2*h+1
  have hb : 0 < b := by dsimp [b]; omega
  rw [multiCount_succ _ _ _ _ hb]
  calc
    _ = sumRange b (fun x => if x < h+1-w then (h+1)^d else 0) := by
      apply sumRange_congr
      intro x _
      by_cases fits : x+w ≤ h
      · have good := (window_low h w x hh).mpr fits
        rw [if_pos good, if_pos (show x < h+1-w by omega)]
        rw [zero_offsets, multiCount_empty]
        intro s hs
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
        have ht' := List.mem_range.mp ht
        exact Nat.div_eq_of_lt (by omega)
      · rw [if_neg (fun ok => fits ((window_low h w x hh).mp ok)), if_neg (show ¬x < h+1-w by omega)]
    _ = _ := by rw [prefix_count, Nat.min_eq_right (show h+1-w ≤ b by dsimp [b]; omega)]

end CarryCorrelation


namespace CarryCorrelation

theorem baseThree_examples :
    balancedProduct 1 4 0 = 16 ∧ balancedProduct 1 4 1 = 8 ∧
    balancedProduct 1 4 2 = 4 ∧ balancedProduct 1 4 13 = 2 ∧
    balancedProduct 1 4 40 = 1 ∧ balancedProduct 1 4 80 = 8 := by decide

end CarryCorrelation

#print axioms CarryCorrelation.pairCount_eq_balancedProduct
#print axioms CarryCorrelation.pairCount_moments
#print axioms CarryCorrelation.energy_three_five_seven
#print axioms CarryCorrelation.good_iff_all_floor_carries
#print axioms CarryCorrelation.baseThree_examples


#print axioms CarryCorrelation.multiCount_eq_product
#print axioms CarryCorrelation.multiCount_consecutive
