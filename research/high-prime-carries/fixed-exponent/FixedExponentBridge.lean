import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.NumberTheory.Primorial
import Mathlib.Data.Nat.Choose.Central

/-!
A uniform fixed-exponent cutoff for the residue-guarded cofactor-carry condition
in Erdős 396, H1 of reduction 81395, and its transfer to the remaining
large-prime density problem.

The integer low-digit and partial-period arguments are from attaboy11's
independently kernel-checked H2 proof (fork commit 6fc5294b05d7e6e03d18bd52bb47969e7f784ebc).
The variable-depth estimate digit_term_le is by Carson1903, reduction 70274,
and the weighted reciprocal-prime estimate is by Cameron-Lyons, proof 84081.
The archived estimates are reproduced below under the registry's Apache-2.0
license. The new union over residue-guarded progressions, fixed-exponent
extraction, and high-prime transfer are from attaboy11's team. See README.md
for precise upstream references and the two exported theorem statements.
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

namespace CarryDensity
open CarryCorrelation

private theorem count_eq_sum (n : Nat) (f : Nat → Bool) :
    ((List.range n).filter f).length = sumRange n (fun x => if f x then 1 else 0) := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih, sumRange]
    cases e : f n <;> simp [e]

/-- The low-digit list has exactly this many entries for a single odd-base period. -/
theorem low_digit_count (h d : Nat) :
    ((List.range ((2*h+1)^d)).filter (good (2*h+1) h d)).length = (h+1)^d := by
  rw [count_eq_sum]
  simpa [multiCount] using multiCount_empty h d

/-- A list of complete periods covering the possible cofactors through X/p. -/
private def cover (p h d X : Nat) : List Nat :=
  (List.range (X/p^(d+1)+1)).flatMap fun k =>
    ((List.range (p^d)).filter (good p h d)).map fun r => r+p^d*k

private theorem cover_length (h d X : Nat) :
    (cover (2*h+1) h d X).length = (X/(2*h+1)^(d+1)+1)*(h+1)^d := by
  simp [cover, low_digit_count, List.map_const', List.sum_replicate_nat]

private theorem in_cover {p h d X n : Nat} (hp : 0<p) (bound : n ≤ X/p)
    (valid : good p h d n = true) : n ∈ cover p h d X := by
  let per := p^d
  have perpos : 0 < per := Nat.pow_pos hp
  have lim : n/per ≤ X/p^(d+1) := by
    have div := Nat.div_le_div_right (c:=per) bound
    simpa [per, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm] using div
  have lift := good_add_period p h d (n%per) (n/per) hp
  have decomp : n%per+per*(n/per) = n := Nat.mod_add_div n per
  change good p h d (n%per+per*(n/per)) = good p h d (n%per) at lift
  rw [decomp] at lift
  refine List.mem_flatMap.mpr ⟨n/per,List.mem_range.mpr (by omega), List.mem_map.mpr ⟨n%per,?_,decomp⟩⟩
  exact List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.mod_lt _ perpos),lift.symm.trans valid⟩

/-- Pointwise count at a prime and a fixed offset. The proof works for any
    odd positive modulus: divisibility singles out at most one position per
    cofactor, and the cofactor lies in a union of complete low-digit periods. -/
theorem exceptional_positions_le (M T i h d : Nat) (positions : List Nat)
    (offset : i+1 < M) (nd : positions.Nodup)
    (inside : ∀ t ∈ positions, t<T)
    (residue : ∀ t ∈ positions, (M*(t+1)-1)%(2*h+1)=i)
    (failure : ∀ t ∈ positions, ∀ j, 1≤j → j≤d →
      2*(((M*(t+1)-1-i)/(2*h+1))%(2*h+1)^j) < (2*h+1)^j) :
    positions.length ≤ (M*T/(2*h+1)^(d+1)+1)*(h+1)^d := by
  let p := 2*h+1
  let f := fun (t : Nat) => (M*(t+1)-1-i)/p
  have hp : 0<p := by dsimp [p];omega
  have reconstruct (t : Nat) (ht : t∈positions) : M*(t+1) = 1+i+p*f t := by
    have add := Nat.mod_add_div (M*(t+1)-1) p
    have res := residue t ht
    change (M*(t+1)-1)%p=i at res
    rw [res] at add
    have bound : M ≤ M*(t+1) := by rw [Nat.mul_succ]; omega
    have sub : M*(t+1)-1-i = p*((M*(t+1)-1)/p) := by omega
    dsimp only [f]
    rw [sub, Nat.mul_div_cancel_left _ hp]
    omega
  have nodup : (positions.map f).Nodup := by
    apply List.pairwise_map.mpr
    apply nd.imp_of_mem
    intro a b ha hb hne eqn
    have prod : M*(a+1)=M*(b+1) := by rw [reconstruct a ha,reconstruct b hb,eqn]
    have := Nat.eq_of_mul_eq_mul_left (by omega : 0<M) prod
    omega
  have incl : positions.map f ⊆ cover p h d (M*T) := by
    intro v hv
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hv
    refine in_cover hp (Nat.div_le_div_right ?_) ((good_iff_low_residues h d (f t)).mpr (failure t ht))
    have hb := Nat.mul_le_mul_left M (show t+1 ≤ T from inside t ht)
    omega
  simpa [p,cover_length] using nodup.length_le_of_subset incl

end CarryDensity

namespace LowCarryDensity

def lowCarryGood (M t p i : ℕ) : Prop :=
  p ≤ 2*i ∨ ∃ j : ℕ, 1 ≤ j ∧ p^j ≤ 2*((M*(t+1)-1-i)/p % p^j)

end LowCarryDensity

namespace CarryBand
open Finset LowCarryDensity

/-- Exceptional progression positions for one specified offset and prime. -/
noncomputable def bad (M T p i : ℕ) : Finset ℕ := by
  classical
  exact (range T).filter (fun t => (M*(t+1)-1)%p=i ∧ ¬lowCarryGood M t p i)

theorem mem_bad {M T p i t : ℕ} : t ∈ bad M T p i ↔
    t<T ∧ (M*(t+1)-1)%p=i ∧ ¬lowCarryGood M t p i := by
  classical
  simp [bad]

/-- The odd-radix period estimate keeps the partially occupied last period. -/
theorem one_prime {M T p i : ℕ} (d : ℕ) (hp : p.Prime) (p3 : 3≤p) (off : i+1<M) :
    (bad M T p i).card ≤ (M*T/p^(d+1)+1)*((p+1)/2)^d := by
  classical
  obtain ⟨h, hh⟩ := hp.odd_of_ne_two (by omega)
  have base : p=2*h+1 := by omega
  let F := bad M T p i
  have raw := CarryDensity.exceptional_positions_le M T i h d F.toList off F.nodup_toList (by
    intro t ht; exact (mem_bad.mp (Finset.mem_toList.mp ht)).1) (by
    intro t ht; rw [←base]; exact (mem_bad.mp (Finset.mem_toList.mp ht)).2.1) (by
    intro t ht j pos _
    have no := (mem_bad.mp (Finset.mem_toList.mp ht)).2.2
    rw [←base]
    exact Nat.lt_of_not_ge (fun witness => no (Or.inr ⟨j,pos,witness⟩)))
  have half : (p+1)/2=h+1 := by omega
  rw [half]
  simpa [base,F] using raw

private theorem sumNat_mono (s : Finset ℕ) (f g : ℕ → ℕ)
    (h : ∀ x ∈ s, f x ≤ g x) : ∑ x ∈ s, f x ≤ ∑ x ∈ s, g x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [sum_insert hx, sum_insert hx]
    exact Nat.add_le_add (h x (mem_insert_self _ _)) (ih (fun y hy => h y (mem_insert_of_mem hy)))

/-- Count all guarded exceptions over the exact progression, for any depths r(p). -/
theorem exceptional_union (k B M T Y : ℕ) (r : ℕ → ℕ) (hB : 2≤B) (hM : k+1<M) :
    ∃ E : Finset ℕ, E ⊆ range T ∧
      E.card ≤ (k+1)*∑ p ∈ (Ioc B Y).filter Nat.Prime, (M*T/p^(r p+1)+1)*((p+1)/2)^(r p) ∧
      ∀ t<T, t∉E → ∀ p, p.Prime → B<p → p≤Y → ∀ i≤k, (M*(t+1)-1)%p=i →
        p≤2*i ∨ ∃ j : ℕ, 1≤j ∧ p^j≤2*((M*(t+1)-1-i)/p%p^j) := by
  classical
  let P := (Ioc B Y).filter Nat.Prime
  let g := fun p => (M*T/p^(r p+1)+1)*((p+1)/2)^(r p)
  let F := fun i => P.biUnion (fun p => bad M T p i)
  let E := (range (k+1)).biUnion F
  refine ⟨E,?_,?_,?_⟩
  · intro t ht
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp ht
    obtain ⟨p,_,h⟩ := mem_biUnion.mp hi
    exact mem_range.mpr (mem_bad.mp h).1
  · have localBound (i : ℕ) (hi : i∈range (k+1)) : (F i).card ≤ ∑ p ∈ P, g p := by
      have ii := mem_range.mp hi
      apply Nat.le_trans card_biUnion_le
      apply sumNat_mono
      intro p hp
      obtain ⟨hpy,prime⟩ := mem_filter.mp hp
      have low := (mem_Ioc.mp hpy).1
      exact one_prime (r p) prime (by omega) (by omega)
    calc
      E.card ≤ ∑ i ∈ range (k+1), (F i).card := card_biUnion_le
      _ ≤ ∑ _i ∈ range (k+1), ∑ p ∈ P, g p := sumNat_mono _ _ _ localBound
      _ = _ := by simp [P,g]
  · intro t ht outside p prime lo hi i ii residue
    apply Classical.byContradiction
    intro failure
    apply outside
    apply mem_biUnion.mpr
    refine ⟨i,mem_range.mpr (by omega),mem_biUnion.mpr ?_⟩
    exact ⟨p,mem_filter.mpr ⟨mem_Ioc.mpr ⟨lo,hi⟩,prime⟩,mem_bad.mpr ⟨ht,residue,failure⟩⟩

end CarryBand

namespace CarryBand
open Finset

/-- Exact weighted tail proved by Cameron-Lyons in upstream #84081. -/
def MertensTail : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ u : ℕ, 2 ≤ u ∧ ∀ B T Y : ℕ, 3 ≤ B → 1 ≤ T → Y ^ (u + 2) ≤ T →
    (∑ p ∈ (Finset.Ioc B Y).filter Nat.Prime,
      (2 / 3 : ℝ) ^ (Nat.log p T - 2) / (p : ℝ)) ≤ ε

/-- Exact pointwise inequality digit_term_le in the R5.H3.R4 reduction. -/
def DigitTerm : Prop :=
  ∀ {T p : ℕ}, p.Prime → 3 ≤ p → 1 ≤ T → 2 ≤ Nat.log p T →
    (((T / p ^ ((Nat.log p T - 2) + 1) + 1) * ((p + 1) / 2) ^ (Nat.log p T - 2) : ℕ) : ℝ) ≤
      2 * (T : ℝ) * ((2 / 3 : ℝ) ^ (Nat.log p T - 2) / (p : ℝ))

/-- At any given dilution C, a fixed positive power cutoff suffices for every
progression length. The error absorbs the final partial periods and all k+1 offsets. -/
theorem bounded_power_band (tail : MertensTail) (digits : DigitTerm)
    (k B M C : ℕ) (hB : 3≤B) (hM : k+1<M) (hC : 0<C) :
    ∃ u : ℕ, 2≤u ∧ ∀ T Y : ℕ, 1≤T → Y^(u+2)≤M*T →
      ∃ E : Finset ℕ, E⊆range T ∧ C*E.card≤T ∧
      ∀ t<T, t∉E → ∀ p, p.Prime → B<p → p≤Y → ∀ i≤k, (M*(t+1)-1)%p=i →
        p≤2*i ∨ ∃ j : ℕ, 1≤j ∧ p^j≤2*((M*(t+1)-1-i)/p%p^j) := by
  classical
  let A : ℕ := C*(k+1)
  have hA : 0 < A := Nat.mul_pos hC (Nat.succ_pos k)
  have hm : 0 < M := by omega
  let eps : ℝ := 1/(2*(A : ℝ)*(M : ℝ))
  have epspos : 0<eps := by dsimp [eps]; positivity
  obtain ⟨u,hu,utail⟩ := tail eps epspos
  refine ⟨u,hu,?_⟩
  intro T Y hT Ypow
  let X := M*T
  have xpos : 1 ≤ X := Nat.mul_pos hm hT
  let r := fun p => Nat.log p X-2
  let P := (Ioc B Y).filter Nat.Prime
  let f := fun p => (X/p^(r p+1)+1)*((p+1)/2)^(r p)
  obtain ⟨E,subset,card,good⟩ := exceptional_union k B M T Y r (by omega) hM
  refine ⟨E,subset,?_,good⟩
  change E.card ≤ (k+1)*∑ p ∈ P, f p at card
  have weighted : (∑ p ∈ P, (f p : ℝ)) ≤ 2*(X : ℝ)*eps := by
    calc
      _ ≤ ∑ p ∈ P, 2*(X : ℝ) * ((2/3 : ℝ)^(r p)/(p:ℝ)) := by
        apply Finset.sum_le_sum
        intro p hp
        obtain ⟨band,prime⟩ := mem_filter.mp hp
        obtain ⟨above,below⟩ := mem_Ioc.mp band
        have pow := (Nat.pow_le_pow_left below (u+2)).trans Ypow
        have lg : 2≤Nat.log p X := by
          have le := Nat.le_log_of_pow_le prime.one_lt pow
          dsimp [X]; omega
        exact digits prime (by omega) xpos lg
      _ = 2*(X:ℝ) * (∑ p ∈ P, (2/3 : ℝ)^(r p)/(p:ℝ)) := (Finset.mul_sum ..).symm
      _ ≤ 2*(X:ℝ)*eps := mul_le_mul_of_nonneg_left (utail B X Y hB xpos Ypow) (by positivity)
  have combine : (A:ℝ)*(∑ p ∈ P, (f p:ℝ)) ≤ (T:ℝ) := by
    calc
      _ ≤ (A:ℝ)*(2*(X:ℝ)*eps) := mul_le_mul_of_nonneg_left weighted (by positivity)
      _ = _ := by
        dsimp [X,eps]
        push_cast
        field_simp [ne_of_gt (show (0:ℝ)<A by exact_mod_cast hA),
          ne_of_gt (show (0:ℝ)<M by exact_mod_cast hm)]
  have wn : A*(∑ p ∈ P, f p) ≤ T := by exact_mod_cast combine
  have v := Nat.mul_le_mul_left C card
  rw [← Nat.mul_assoc] at v
  exact v.trans wn

end CarryBand

namespace CarryBand
open Finset

/-- Choose a maximal admissible integer as the end of the prime interval. -/
theorem fixed_exponent (tail : MertensTail) (digits : DigitTerm)
    (k B M C : ℕ) (hB : 3≤B) (hM : k+1<M) (hC : 0<C) :
    ∃ u : ℕ, 2≤u ∧ ∀ T : ℕ, 1≤T →
      ∃ E : Finset ℕ, E⊆range T ∧ C*E.card≤T ∧
      ∀ t<T, t∉E → ∀ p, p.Prime → B<p → p^(u+2)≤M*T → ∀ i≤k, (M*(t+1)-1)%p=i →
        p≤2*i ∨ ∃ j : ℕ, 1≤j ∧ p^j≤2*((M*(t+1)-1-i)/p%p^j) := by
  obtain ⟨u,hu,all⟩ := bounded_power_band tail digits k B M C hB hM hC
  refine ⟨u,hu,?_⟩
  intro T hT
  let X := M*T
  let Y := Nat.findGreatest (fun n => n^(u+2)≤X) X
  have Ypower : Y^(u+2) ≤ X := Nat.findGreatest_spec (P:=(fun n => n^(u+2)≤X)) (m:=0) (by omega) (by simp)
  obtain ⟨E,sub,card,out⟩ := all T Y hT Ypower
  refine ⟨E,sub,card,?_⟩
  intro t ht notin p prime lo pow i hi res
  have below : p ≤ X := Nat.le_trans (Nat.le_pow (by omega : 0<u+2)) pow
  have endpt : p ≤ Y := Nat.le_findGreatest below pow
  exact out t ht notin p prime lo endpt i hi res
end CarryBand

namespace CarryBand
open Finset

/-- The sole residual needs a jointly good positive-density set only for
prime bases above the chosen fixed positive power of the ambient interval. -/
def FixedHighCore : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 3 ≤ B ∧ k < B ∧ ∀ M : ℕ, k+1<M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∀ u : ℕ, 2≤u → ∀ T₀ : ℕ, ∃ T ≥ T₀, ∃ G : Finset ℕ, G ⊆ range T ∧
      (2*(k+1)+2)*T < B*G.card ∧
      ∀ t∈G, ∀ p : ℕ, p.Prime → B<p → M*T < p^(u+2) →
        ∀ i≤k, (M*(t+1)-1)%p=i →
          p≤2*i ∨ ∃ j : ℕ, 1≤j ∧ p^j ≤ 2*((M*(t+1)-1-i)/p % p^j)

def Original : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 ≤ B ∧ k < B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∀ T₀ : ℕ, ∃ T ≥ T₀, ∃ G : Finset ℕ, G ⊆ range T ∧
      (2 * (k + 1) + 1) * T < B * G.card ∧
      ∀ t ∈ G, ∀ p : ℕ, p.Prime → B < p →
        M * T < p ^ (Nat.log 2 (Nat.log 2 (M * T)) + 2) →
        ∀ i ≤ k, (M * (t + 1) - 1) % p = i →
          p ≤ 2 * i ∨ ∃ j : ℕ, 1 ≤ j ∧
            p ^ j ≤ 2 * ((M * (t + 1) - 1 - i) / p % p ^ j)

theorem original_of_fixed_high (tail : MertensTail) (digits : DigitTerm)
    (core : FixedHighCore) : Original := by
  classical
  intro k
  obtain ⟨B,hB,hk,fn⟩ := core k
  refine ⟨B,by omega,hk,?_⟩
  intro M hM factors T₀
  obtain ⟨u,hu,band⟩ := fixed_exponent tail digits k B M B hB hM (by omega)
  obtain ⟨T,ht,G,sub,size,high⟩ := fn M hM factors u hu (max 1 T₀)
  have hT : 1≤T := Nat.le_trans (Nat.le_max_left ..) ht
  obtain ⟨E,_,err,low⟩ := band T hT
  refine ⟨T,Nat.le_trans (Nat.le_max_right ..) ht,G \ E,Finset.sdiff_subset.trans sub,?_,?_⟩
  · have card : G.card ≤ (G \ E).card+E.card := card_le_card_sdiff_add_card
    have multiplied := Nat.mul_le_mul_left B card
    rw [Nat.mul_add] at multiplied
    have lhs : (2*(k+1)+2)*T = (2*(k+1)+1)*T+T := by rw [show 2*(k+1)+2 = 2*(k+1)+1+1 by omega, Nat.add_mul, Nat.one_mul]
    rw [lhs] at size
    omega
  · intro t ht p prime above _ i small residue
    obtain ⟨htG,htE⟩ := mem_sdiff.mp ht
    by_cases med : p^(u+2)≤M*T
    · exact low t (mem_range.mp (sub htG)) htE p prime above med i small residue
    · exact high t htG p prime above (by omega) i small residue
end CarryBand

namespace CarryBand.Archive

theorem digit_term_le {T p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hT : 1 ≤ T)
    (hlog2 : 2 ≤ Nat.log p T) :
    (((T / p ^ ((Nat.log p T - 2) + 1) + 1) * ((p + 1) / 2) ^ (Nat.log p T - 2) : ℕ) : ℝ) ≤
      2 * (T : ℝ) * ((2 / 3 : ℝ) ^ (Nat.log p T - 2) / (p : ℝ)) := by
  set r := Nat.log p T - 2 with hr_def
  have hr2 : r + 2 = Nat.log p T := by omega
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hhalf_nat : 3 * ((p + 1) / 2) ≤ 2 * p := by omega
  have hhalf : (((p + 1) / 2 : ℕ) : ℝ) ≤ (2 / 3 : ℝ) * (p : ℝ) := by
    have hR : (3 : ℝ) * (((p + 1) / 2 : ℕ) : ℝ) ≤ 2 * (p : ℝ) := by exact_mod_cast hhalf_nat
    linarith
  have hpow_half : ((((p + 1) / 2) ^ r : ℕ) : ℝ) ≤ (2 / 3 : ℝ) ^ r * (p : ℝ) ^ r := by
    push_cast
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hhalf r
  have hpow_le_T : p ^ (r + 2) ≤ T := by
    rw [hr2]
    exact Nat.pow_log_le_self p (by omega)
  have hpow_le_TR : (p : ℝ) ^ r * (p : ℝ) ≤ (T : ℝ) := by
    have h1 : p ^ r * p ≤ p ^ (r + 2) := by
      rw [show r + 2 = r + 1 + 1 by omega, pow_succ, pow_succ]
      exact Nat.le_mul_of_pos_right (p ^ r * p) (by omega : 0 < p)
    have h2 : p ^ r * p ≤ T := h1.trans hpow_le_T
    exact_mod_cast h2
  have hdiv_le : ((T / p ^ (r + 1) : ℕ) : ℝ) ≤ (T : ℝ) / (p : ℝ) ^ (r + 1) := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self T (p ^ (r + 1))
  have hterm1 : ((T / p ^ (r + 1) : ℕ) : ℝ) * ((((p + 1) / 2) ^ r : ℕ) : ℝ) ≤
      (T : ℝ) * ((2 / 3 : ℝ) ^ r / (p : ℝ)) := by
    calc ((T / p ^ (r + 1) : ℕ) : ℝ) * ((((p + 1) / 2) ^ r : ℕ) : ℝ)
        ≤ ((T : ℝ) / (p : ℝ) ^ (r + 1)) * ((2 / 3 : ℝ) ^ r * (p : ℝ) ^ r) :=
          mul_le_mul hdiv_le hpow_half (by positivity) (by positivity)
      _ = (T : ℝ) * ((2 / 3 : ℝ) ^ r / (p : ℝ)) := by
          rw [pow_succ]
          field_simp [ne_of_gt hp_pos]
  have hterm2 : ((((p + 1) / 2) ^ r : ℕ) : ℝ) ≤ (T : ℝ) * ((2 / 3 : ℝ) ^ r / (p : ℝ)) := by
    have hpr : (p : ℝ) ^ r ≤ (T : ℝ) / (p : ℝ) := (le_div_iff₀ hp_pos).mpr hpow_le_TR
    calc ((((p + 1) / 2) ^ r : ℕ) : ℝ)
        ≤ (2 / 3 : ℝ) ^ r * (p : ℝ) ^ r := hpow_half
      _ ≤ (2 / 3 : ℝ) ^ r * ((T : ℝ) / (p : ℝ)) :=
          mul_le_mul_of_nonneg_left hpr (by positivity)
      _ = (T : ℝ) * ((2 / 3 : ℝ) ^ r / (p : ℝ)) := by ring
  have hcast :
      (((T / p ^ (r + 1) + 1) * ((p + 1) / 2) ^ r : ℕ) : ℝ) =
      ((T / p ^ (r + 1) : ℕ) : ℝ) * ((((p + 1) / 2) ^ r : ℕ) : ℝ) +
        ((((p + 1) / 2) ^ r : ℕ) : ℝ) := by
    push_cast
    ring
  rw [hcast]
  linarith

end CarryBand.Archive

/- The proof body is from Cameron-Lyons, open-math-agents PR 84081,
   blob 7d4cec98840bed863a30dbcceca812c0ab3f26d9. -/

namespace OMA.P_Erdos396_erdos_396_R5_H3_R4_H1

open Finset

private lemma prime_dvd_centralBinom {n p : ℕ} (hp : p.Prime) (hgt : n < p) (hle : p ≤ 2 * n) :
    p ∣ n.centralBinom := by
  have h1 : p ∣ (2 * n).factorial := hp.dvd_factorial.mpr hle
  have h2 : ¬ p ∣ n.factorial := fun h => by
    have := hp.dvd_factorial.mp h
    omega
  have hmul : (2 * n).choose n * (n.factorial * n.factorial) = (2 * n).factorial := by
    have hc := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
    rw [show 2 * n - n = n by omega] at hc
    simpa [mul_assoc] using hc
  have hdvd : p ∣ (2 * n).choose n * (n.factorial * n.factorial) := by
    rw [hmul]; exact h1
  rcases hp.dvd_mul.mp hdvd with h | h
  · simpa [Nat.centralBinom] using h
  · rcases hp.dvd_mul.mp h with h' | h' <;> exact absurd h' h2

private lemma dyadic_prime_recip_le (j : ℕ) (hj : 1 ≤ j) :
    (∑ p ∈ (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤
      (2 : ℝ) / (j : ℝ) := by
  set Q := (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime
  set n := 2 ^ j
  have h2n : 2 ^ (j + 1) = 2 * n := by ring
  have hprod_dvd : (∏ p ∈ Q, p) ∣ n.centralBinom := by
    apply Finset.prod_primes_dvd
    · intro p hp
      exact (Finset.mem_filter.mp hp).2.prime
    · intro p hp
      have hmem := Finset.mem_filter.mp hp
      have hIoc := Finset.mem_Ioc.mp hmem.1
      rw [h2n] at hIoc
      exact prime_dvd_centralBinom hmem.2 hIoc.1 hIoc.2
  have hcb_pos : 0 < n.centralBinom := Nat.centralBinom_pos n
  have hprod_le : (∏ p ∈ Q, p) ≤ 2 ^ (2 * n) := by
    calc ∏ p ∈ Q, p ≤ n.centralBinom := Nat.le_of_dvd hcb_pos hprod_dvd
      _ ≤ 4 ^ n := Nat.centralBinom_le_four_pow n
      _ = 2 ^ (2 * n) := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  have hpow_le : (2 ^ j) ^ Q.card ≤ ∏ p ∈ Q, p := by
    calc (2 ^ j) ^ Q.card = ∏ _p ∈ Q, (2 ^ j) := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ Q, p := by
        apply Finset.prod_le_prod'
        intro p hp
        have hIoc := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
        omega
  have hcard_mul : j * Q.card ≤ 2 * n := by
    have hpow : 2 ^ (j * Q.card) ≤ 2 ^ (2 * n) := by
      rw [pow_mul]
      exact hpow_le.trans hprod_le
    exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hpow
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  calc ∑ p ∈ Q, (1 : ℝ) / (p : ℝ)
      ≤ ∑ _p ∈ Q, (1 : ℝ) / (n : ℝ) := by
        apply Finset.sum_le_sum
        intro p hp
        have hIoc := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
        have hp_gt : (n : ℝ) < (p : ℝ) := by exact_mod_cast hIoc.1
        exact one_div_le_one_div_of_le hn_pos (le_of_lt hp_gt)
    _ = (Q.card : ℝ) / (n : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (2 : ℝ) / (j : ℝ) := by
        rw [div_le_div_iff₀ hn_pos hj_pos]
        have hR : (j : ℝ) * (Q.card : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hcard_mul
        linarith

private lemma band_sum_le_three (L m : ℕ) (hm : 2 ≤ m) :
    (∑ j ∈ (Finset.range (L + 1)).filter (fun j => 2 ≤ j ∧ j * m ≤ L ∧ L < (j + 1) * (m + 1)),
      (2 : ℝ) / (j : ℝ)) ≤ 3 := by
  set S := (Finset.range (L + 1)).filter (fun j => 2 ≤ j ∧ j * m ≤ L ∧ L < (j + 1) * (m + 1))
  by_cases hne : S.Nonempty
  · set a := S.min' hne
    set b := S.max' hne
    have ha_mem : a ∈ S := Finset.min'_mem S hne
    have hb_mem : b ∈ S := Finset.max'_mem S hne
    have ha_prop := (Finset.mem_filter.mp ha_mem).2
    have hb_prop := (Finset.mem_filter.mp hb_mem).2
    set S1 := S.filter (fun j => j ≤ a + 1)
    set S2 := S.filter (fun j => a + 2 ≤ j)
    have hS_split : (∑ j ∈ S, (2 : ℝ) / (j : ℝ)) =
        (∑ j ∈ S1, (2 : ℝ) / (j : ℝ)) + (∑ j ∈ S2, (2 : ℝ) / (j : ℝ)) := by
      have hdisj : Disjoint S1 S2 := by
        rw [Finset.disjoint_filter]
        intro j _ h1 h2; omega
      have hunion : S1 ∪ S2 = S := by
        ext j
        simp only [S1, S2, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h; by_cases hle : j ≤ a + 1 <;> [left; right] <;> exact ⟨h, by omega⟩
      rw [← Finset.sum_union hdisj, hunion]
    have hS1_sub : S1 ⊆ {a, a + 1} := by
      intro j hj
      have hjS := (Finset.mem_filter.mp hj).1
      have hjle := (Finset.mem_filter.mp hj).2
      have hja : a ≤ j := Finset.min'_le S j hjS
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    have hS1_card : S1.card ≤ 2 := (Finset.card_le_card hS1_sub).trans Finset.card_le_two
    have hS1_le : (∑ j ∈ S1, (2 : ℝ) / (j : ℝ)) ≤ 2 := by
      calc ∑ j ∈ S1, (2 : ℝ) / (j : ℝ)
          ≤ ∑ _j ∈ S1, (1 : ℝ) := by
            apply Finset.sum_le_sum
            intro j hj
            have hj2 : 2 ≤ j := ((Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2).1
            have hjR : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj2
            rw [div_le_one (by linarith)]
            exact hjR
        _ = (S1.card : ℝ) := by simp
        _ ≤ 2 := by exact_mod_cast hS1_card
    have hS2_le : (∑ j ∈ S2, (2 : ℝ) / (j : ℝ)) ≤ 1 := by
      by_cases hS2ne : S2.Nonempty
      · have hab : a + 2 ≤ b := by
          obtain ⟨j, hj⟩ := hS2ne
          have hjS := (Finset.mem_filter.mp hj).1
          have hj2 := (Finset.mem_filter.mp hj).2
          have hjb : j ≤ b := Finset.le_max' S j hjS
          omega
        have hS2_sub : S2 ⊆ Finset.Icc (a + 2) b := by
          intro j hj
          have hjS := (Finset.mem_filter.mp hj).1
          have hj2 := (Finset.mem_filter.mp hj).2
          exact Finset.mem_Icc.mpr ⟨hj2, Finset.le_max' S j hjS⟩
        have hS2_card : S2.card ≤ b - (a + 1) := by
          have hc := Finset.card_le_card hS2_sub
          rw [Nat.card_Icc] at hc
          omega
        have hL_pos : 0 < L := by
          have := hb_prop.2.1
          have := ha_prop.1
          nlinarith
        have hL_posR : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
        have hdiff_mul : (b - (a + 1)) * (m * (m + 1)) ≤ L := by
          have h1 : (a + 1) * (m + 1) ≥ L + 1 := ha_prop.2.2
          have h2 : b * m ≤ L := hb_prop.2.1
          have h3 : (b - (a + 1)) * (m * (m + 1)) + (a + 1) * (m + 1) * m = b * m * (m + 1) := by
            zify [show a + 1 ≤ b by omega]
            ring
          nlinarith
        have hterm : ∀ j ∈ S2, (2 : ℝ) / (j : ℝ) ≤ 2 * ((m + 1 : ℕ) : ℝ) / (L : ℝ) := by
          intro j hj
          have hj_ge : a + 2 ≤ j := (Finset.mem_filter.mp hj).2
          have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
          rw [div_le_div_iff₀ hj_pos hL_posR]
          have hnat : L ≤ j * (m + 1) := by
            have := ha_prop.2.2
            nlinarith
          have hR : (L : ℝ) ≤ (j : ℝ) * ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
          linarith
        calc ∑ j ∈ S2, (2 : ℝ) / (j : ℝ)
            ≤ ∑ _j ∈ S2, 2 * ((m + 1 : ℕ) : ℝ) / (L : ℝ) := Finset.sum_le_sum hterm
          _ = (S2.card : ℝ) * (2 * ((m + 1 : ℕ) : ℝ) / (L : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((b - (a + 1) : ℕ) : ℝ) * (2 * ((m + 1 : ℕ) : ℝ) / (L : ℝ)) := by
              apply mul_le_mul_of_nonneg_right
              · exact_mod_cast hS2_card
              · positivity
          _ ≤ 1 := by
              rw [mul_div_assoc', div_le_one hL_posR]
              have hR : ((b - (a + 1) : ℕ) : ℝ) * ((m : ℝ) * ((m + 1 : ℕ) : ℝ)) ≤ (L : ℝ) := by
                have := (Nat.cast_le (α := ℝ)).mpr hdiff_mul
                push_cast at this ⊢
                linarith
              have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
              have hnonneg : 0 ≤ ((b - (a + 1) : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) := by positivity
              nlinarith
      · rw [Finset.not_nonempty_iff_eq_empty.mp hS2ne, Finset.sum_empty]
        norm_num
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    norm_num

theorem solution_aux : CarryBand.MertensTail := by
  intro ε hε
  have htend : Filter.Tendsto (fun u : ℕ => (9 : ℝ) * (2 / 3 : ℝ) ^ u) Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun u : ℕ => (2 / 3 : ℝ) ^ u) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using h0.const_mul 9
  obtain ⟨u0, hu0⟩ := Filter.eventually_atTop.mp (htend.eventually (Iio_mem_nhds hε))
  refine ⟨max u0 2, le_max_right _ _, ?_⟩
  set u := max u0 2
  have h9le : (9 : ℝ) * (2 / 3 : ℝ) ^ u ≤ ε := le_of_lt (hu0 u (le_max_left _ _))
  intro B T Y hB hT hYT
  set P := (Finset.Ioc B Y).filter Nat.Prime
  set L := Nat.log 2 T
  have h2L_le : 2 ^ L ≤ T := Nat.pow_log_le_self 2 (by omega)
  have hT_lt : T < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) T
  let S : ℕ → Finset ℕ := fun m =>
    (Finset.range (L + 1)).filter (fun j => 2 ≤ j ∧ j * m ≤ L ∧ L < (j + 1) * (m + 1))
  let Q : ℕ → Finset ℕ := fun j => (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime
  have hmaps : ∀ p ∈ P,
      Nat.log p T ∈ Finset.Icc (u + 2) L ∧
      Nat.log 2 (p - 1) ∈ S (Nat.log p T) ∧
      p ∈ Q (Nat.log 2 (p - 1)) := by
    intro p hp
    have hpP : p.Prime := (Finset.mem_filter.mp hp).2
    have hIoc := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
    have hp5 : 5 ≤ p := by
      have hp4 : 4 ≤ p := by omega
      have hne4 : p ≠ 4 := fun h => by rw [h] at hpP; norm_num at hpP
      omega
    set m := Nat.log p T
    set j := Nat.log 2 (p - 1)
    have hm_ge : u + 2 ≤ m := by
      have hpow : p ^ (u + 2) ≤ T := (Nat.pow_le_pow_left hIoc.2 (u + 2)).trans hYT
      exact Nat.le_log_of_pow_le hpP.one_lt hpow
    have hm_le : m ≤ L := by
      have h2m : 2 ^ m < 2 ^ (L + 1) := by
        calc 2 ^ m ≤ p ^ m := Nat.pow_le_pow_left hpP.two_le m
          _ ≤ T := Nat.pow_log_le_self p (by omega)
          _ < 2 ^ (L + 1) := hT_lt
      have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h2m
      omega
    have hj_ge : 2 ≤ j := Nat.le_log_of_pow_le (by norm_num) (by omega : 2 ^ 2 ≤ p - 1)
    have h2j_lt : 2 ^ j < p := by
      have h1 : 2 ^ j ≤ p - 1 := Nat.pow_log_le_self 2 (by omega : p - 1 ≠ 0)
      omega
    have hp_le_2j1 : p ≤ 2 ^ (j + 1) := by
      have h1 : p - 1 < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (p - 1)
      omega
    have hjm_le : j * m ≤ L := by
      have hpow : 2 ^ (j * m) < 2 ^ (L + 1) := by
        calc 2 ^ (j * m) = (2 ^ j) ^ m := pow_mul 2 j m
          _ ≤ p ^ m := Nat.pow_le_pow_left (le_of_lt h2j_lt) m
          _ ≤ T := Nat.pow_log_le_self p (by omega)
          _ < 2 ^ (L + 1) := hT_lt
      have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hpow
      omega
    have hj_le_L : j < L + 1 := by
      have : 2 ≤ m := by omega
      nlinarith
    have hL_lt : L < (j + 1) * (m + 1) := by
      have hpow : 2 ^ L < 2 ^ ((j + 1) * (m + 1)) := by
        calc 2 ^ L ≤ T := h2L_le
          _ < p ^ (m + 1) := Nat.lt_pow_succ_log_self hpP.one_lt T
          _ ≤ (2 ^ (j + 1)) ^ (m + 1) := Nat.pow_le_pow_left hp_le_2j1 (m + 1)
          _ = 2 ^ ((j + 1) * (m + 1)) := (pow_mul 2 (j + 1) (m + 1)).symm
      exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hpow
    refine ⟨Finset.mem_Icc.mpr ⟨hm_ge, hm_le⟩, ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj_le_L, hj_ge, hjm_le, hL_lt⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨h2j_lt, hp_le_2j1⟩, hpP⟩
  -- Group P by m = Nat.log p T, then by j = Nat.log 2 (p - 1)
  have hstep1 :
      (∑ p ∈ P, (2 / 3 : ℝ) ^ (Nat.log p T - 2) / (p : ℝ)) ≤
      ∑ m ∈ Finset.Icc (u + 2) L, (2 / 3 : ℝ) ^ (m - 2) *
        ∑ j ∈ S m, ∑ p ∈ Q j, (1 : ℝ) / (p : ℝ) := by
    have hfiber :
        (∑ p ∈ P, (2 / 3 : ℝ) ^ (Nat.log p T - 2) / (p : ℝ)) =
        ∑ m ∈ Finset.Icc (u + 2) L,
          ∑ p ∈ P.filter (fun p => Nat.log p T = m), (2 / 3 : ℝ) ^ (m - 2) / (p : ℝ) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun p => Nat.log p T)
        (fun p hp => (hmaps p hp).1)]
      apply Finset.sum_congr rfl
      intro m _
      apply Finset.sum_congr rfl
      intro p hp
      rw [(Finset.mem_filter.mp hp).2]
    rw [hfiber]
    apply Finset.sum_le_sum
    intro m _
    set Pm := P.filter (fun p => Nat.log p T = m)
    have hfactor :
        (∑ p ∈ Pm, (2 / 3 : ℝ) ^ (m - 2) / (p : ℝ)) =
        (2 / 3 : ℝ) ^ (m - 2) * ∑ p ∈ Pm, (1 : ℝ) / (p : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _; ring
    rw [hfactor]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hfiber2 :
        (∑ p ∈ Pm, (1 : ℝ) / (p : ℝ)) =
        ∑ j ∈ S m, ∑ p ∈ Pm.filter (fun p => Nat.log 2 (p - 1) = j), (1 : ℝ) / (p : ℝ) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun p => Nat.log 2 (p - 1))]
      intro p hp
      have hpP := (Finset.mem_filter.mp hp).1
      have hlog := (Finset.mem_filter.mp hp).2
      rw [← hlog]
      exact (hmaps p hpP).2.1
    rw [hfiber2]
    apply Finset.sum_le_sum
    intro j _
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      have hpPm := (Finset.mem_filter.mp hp).1
      have hj := (Finset.mem_filter.mp hp).2
      have hpP := (Finset.mem_filter.mp hpPm).1
      rw [← hj]
      exact (hmaps p hpP).2.2
    · intro p _ _; positivity
  have hstep2 :
      (∑ m ∈ Finset.Icc (u + 2) L, (2 / 3 : ℝ) ^ (m - 2) *
        ∑ j ∈ S m, ∑ p ∈ Q j, (1 : ℝ) / (p : ℝ)) ≤
      ∑ m ∈ Finset.Icc (u + 2) L, (2 / 3 : ℝ) ^ (m - 2) * 3 := by
    apply Finset.sum_le_sum
    intro m hm
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hm2 : 2 ≤ m := by
      have := (Finset.mem_Icc.mp hm).1
      omega
    calc ∑ j ∈ S m, ∑ p ∈ Q j, (1 : ℝ) / (p : ℝ)
        ≤ ∑ j ∈ S m, (2 : ℝ) / (j : ℝ) := by
          apply Finset.sum_le_sum
          intro j hj
          have hj1 : 1 ≤ j := by
            have := ((Finset.mem_filter.mp hj).2).1
            omega
          exact dyadic_prime_recip_le j hj1
      _ ≤ 3 := band_sum_le_three L m hm2
  have hstep3 :
      (∑ m ∈ Finset.Icc (u + 2) L, (2 / 3 : ℝ) ^ (m - 2) * 3) ≤ (9 : ℝ) * (2 / 3 : ℝ) ^ u := by
    by_cases hLu : u + 2 ≤ L
    · set K := L - (u + 2) + 1
      have hreindex :
          (∑ m ∈ Finset.Icc (u + 2) L, (2 / 3 : ℝ) ^ (m - 2) * 3) =
          3 * (2 / 3 : ℝ) ^ u * ∑ r ∈ Finset.range K, (2 / 3 : ℝ) ^ r := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun m _ => m - (u + 2)) ?_ ?_ ?_ ?_
        · intro m hm
          have := Finset.mem_Icc.mp hm
          exact Finset.mem_range.mpr (by omega)
        · intro m1 hm1 m2 hm2 h
          have := Finset.mem_Icc.mp hm1
          have := Finset.mem_Icc.mp hm2
          omega
        · intro r hr
          refine ⟨u + 2 + r, Finset.mem_Icc.mpr ⟨by omega, ?_⟩, by omega⟩
          have := Finset.mem_range.mp hr
          omega
        · intro m hm
          have := Finset.mem_Icc.mp hm
          rw [show m - 2 = u + (m - (u + 2)) by omega, pow_add]
          ring
      rw [hreindex]
      have hgeom : (∑ r ∈ Finset.range K, (2 / 3 : ℝ) ^ r) ≤ 3 := by
        rw [geom_sum_eq (by norm_num : (2 / 3 : ℝ) ≠ 1)]
        have heq : ((2 / 3 : ℝ) ^ K - 1) / (2 / 3 - 1) = 3 * (1 - (2 / 3 : ℝ) ^ K) := by ring
        rw [heq]
        have hnn : (0 : ℝ) ≤ (2 / 3 : ℝ) ^ K := by positivity
        linarith
      nlinarith [show (0 : ℝ) ≤ (2 / 3 : ℝ) ^ u by positivity]
    · have hempty : Finset.Icc (u + 2) L = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hempty, Finset.sum_empty]
      positivity
  linarith


end OMA.P_Erdos396_erdos_396_R5_H3_R4_H1

namespace CarryBand
open Finset

theorem fixed_exponent_unconditional
    (k B M C : ℕ) (hB : 3≤B) (hM : k+1<M) (hC : 0<C) :
    ∃ u : ℕ, 2≤u ∧ ∀ T : ℕ, 1≤T →
      ∃ E : Finset ℕ, E⊆range T ∧ C*E.card≤T ∧
      ∀ t<T, t∉E → ∀ p, p.Prime → B<p → p^(u+2)≤M*T → ∀ i≤k, (M*(t+1)-1)%p=i →
        p≤2*i ∨ ∃ j : ℕ, 1≤j ∧ p^j≤2*((M*(t+1)-1-i)/p%p^j) := fixed_exponent OMA.P_Erdos396_erdos_396_R5_H3_R4_H1.solution_aux (@Archive.digit_term_le) k B M C hB hM hC

theorem reduced_to_large_prime_core (core : FixedHighCore) : Original :=
  original_of_fixed_high OMA.P_Erdos396_erdos_396_R5_H3_R4_H1.solution_aux (@Archive.digit_term_le) core

end CarryBand

#print axioms CarryBand.fixed_exponent_unconditional
#print axioms CarryBand.reduced_to_large_prime_core
