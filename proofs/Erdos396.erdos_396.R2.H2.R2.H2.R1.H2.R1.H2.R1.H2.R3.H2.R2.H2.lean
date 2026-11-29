import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R3_H2_R2
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Log

/-!
For one offset and one odd prime, all low cofactor digits must lie in the
lower half of the radix if no doubling carry occurs. We count entire radix
periods, including a final covering period. Small bases give exponential
decay. Each dyadic interval of larger bases costs at most the same amount.
The explicit length threshold absorbs the fixed progression dilation and all
offsets. This reuses the attaboy11 team's low-digit counting lemmas and the
small-prime cutoff formulation of the parent reduction in PR 81395.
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

namespace CarryDensity

/-- Bernoulli's inequality without division. -/
theorem radix_power_loss (p d : Nat) (hd : d ≤ p) :
    (p+1)^d * (p-d) ≤ p^(d+1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have ih' := ih (by omega)
    have step : (p+1) * (p-(d+1)) ≤ p * (p-d) := by
      obtain ⟨e,he⟩ : ∃ e, p = d+1+e := ⟨p-(d+1), by omega⟩
      have h₁ : p-(d+1) = e := by omega
      have h₂ : p-d = e+1 := by omega
      rw [h₁,h₂,Nat.add_mul,Nat.mul_add]
      simp
      omega
    calc
      (p+1)^(d+1) * (p-(d+1)) = (p+1)^d * ((p+1)*(p-(d+1))) := by rw [Nat.pow_succ, Nat.mul_assoc]
      _ ≤ (p+1)^d * (p*(p-d)) := Nat.mul_le_mul_left _ step
      _ = ((p+1)^d*(p-d))*p := by ac_rfl
      _ ≤ p^(d+1)*p := Nat.mul_le_mul_right _ ih'
      _ = p^(d+1+1) := (Nat.pow_succ ..).symm

/-- Replacing half a radix by the ceiling costs at most a factor of two when the radix is large. -/
theorem rounded_power_large (p d : Nat) (hp : 0<p) (hd : 2*d ≤ p) :
    (p+1)^d ≤ 2*p^d := by
  have h := radix_power_loss p d (by omega)
  rw [Nat.pow_succ] at h
  have hsmall : p ≤ 2*(p-d) := by omega
  have hmul := Nat.mul_le_mul_left ((p+1)^d) hsmall
  have hcap := Nat.mul_le_mul_left 2 h
  have hfinal : (p+1)^d*p ≤ (2*p^d)*p := by
    calc
      _ ≤ (p+1)^d * (2*(p-d)) := hmul
      _ = 2*((p+1)^d*(p-d)) := by ac_rfl
      _ ≤ 2*(p^d*p) := hcap
      _ = _ := by ac_rfl
  exact Nat.le_of_mul_le_mul_right hfinal hp

/-- A quadratic lower bound on exponential growth, enough to discard the small radices. -/
theorem quadratic_decay (d : Nat) : d*d*2^d ≤ 16*3^d := by
  induction d with
  | zero => decide
  | succ d ih =>
    by_cases h : d < 5
    · have hh : d=0 ∨ d=1 ∨ d=2 ∨ d=3 ∨ d=4 := by omega
      rcases hh with rfl|rfl|rfl|rfl|rfl <;> decide
    · have h5 : 5 ≤ d := by omega
      have sq := Nat.mul_le_mul_right d h5
      have step : (d+1)*(d+1)*2 ≤ 3*(d*d) := by
        simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
        omega
      calc
        _ = ((d+1)*(d+1)*2)*2^d := by rw [Nat.pow_succ]; ac_rfl
        _ ≤ (3*(d*d))*2^d := Nat.mul_le_mul_right _ step
        _ = 3*(d*d*2^d) := by ac_rfl
        _ ≤ 3*(16*3^d) := Nat.mul_le_mul_left _ ih
        _ = _ := by rw [Nat.pow_succ]; ac_rfl


/-- Sum over the half-open interval with the indicated start and length. -/
def blockSum (start n : Nat) (f : Nat → Nat) : Nat := ((List.range' start n).map f).sum

theorem blockSum_split (a m n : Nat) (f : Nat → Nat) :
    blockSum a (m+n) f = blockSum a m f + blockSum (a+m) n f := by
  unfold blockSum
  rw [← List.range'_append_1 (s:=a) (m:=m) (n:=n), List.map_append, List.sum_append]

theorem blockSum_scale_bound (a n c b : Nat) (f : Nat → Nat)
    (hyp : ∀ x, a≤x → x<a+n → c*f x ≤ b) :
    c*blockSum a n f ≤ n*b := by
  induction n with
  | zero => simp [blockSum]
  | succ n ih =>
    rw [blockSum_split a n 1, Nat.mul_add, Nat.succ_mul]
    have hpoint := hyp (a+n) (by omega) (by omega)
    have hprev := ih (fun x ha hx => hyp x ha (by omega))
    simpa [blockSum] using Nat.add_le_add hprev hpoint

theorem blockSum_mono (a n : Nat) (f g : Nat → Nat) (hyp : ∀ x, f x ≤ g x) :
    blockSum a n f ≤ blockSum a n g := by
  induction n with
  | zero => simp [blockSum]
  | succ n ih =>
    rw [blockSum_split a n 1, blockSum_split a n 1]
    simpa [blockSum] using Nat.add_le_add ih (hyp (a+n))

theorem blockSum_add (a n : Nat) (f g : Nat → Nat) :
    blockSum a n (fun x => f x + g x) = blockSum a n f + blockSum a n g := by
  induction n with
  | zero => simp [blockSum]
  | succ n ih =>
    rw [blockSum_split a n 1, blockSum_split a n 1, blockSum_split a n 1, ih]
    simp only [blockSum,List.range'_one,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
    omega

/-- Truncating a nonnegative sum at the end of its support can only increase it. -/
theorem blockSum_of_support (N L : Nat) (f : Nat → Nat)
    (hf : ∀ p, L≤p → f p=0) : blockSum 0 N f ≤ blockSum 0 L f := by
  by_cases h : N ≤ L
  · have split := blockSum_split 0 N (L-N) f
    rw [Nat.add_sub_of_le h] at split
    omega
  · have ht := blockSum_scale_bound L (N-L) 1 0 f (fun x hL _ => by simp [hf x hL])
    have split := blockSum_split 0 L (N-L) f
    rw [Nat.add_sub_of_le (by omega : L≤N)] at split
    simp only [Nat.zero_add,Nat.one_mul,Nat.mul_zero] at split ht
    omega

/-- The per-prime denominator is uniform within each dyadic bin. -/
theorem dyadic_bound (J scale cap : Nat) (f : Nat → Nat) (fzero : f 0 = 0)
    (h : ∀ p, scale*p*f p ≤ cap) :
    scale*blockSum 0 (2^J) f ≤ J*cap := by
  induction J with
  | zero => simp [blockSum,fzero]
  | succ J ih =>
    have hn : 0<2^J := Nat.pow_pos (by decide : 0<2)
    have hb := blockSum_scale_bound (2^J) (2^J) (2^J*scale) cap f (by
      intro x hx _
      calc
        (2^J*scale)*f x = (scale*2^J)*f x := by ac_rfl
        _ ≤ (scale*x)*f x := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hx)
        _ ≤ _ := h x)
    rw [Nat.mul_assoc] at hb
    have hbin := Nat.le_of_mul_le_mul_left hb hn
    have hpow : 2^(J+1)=2^J+2^J := by rw [Nat.pow_succ]; omega
    rw [hpow, blockSum_split, Nat.zero_add, Nat.mul_add, Nat.succ_mul]
    exact Nat.add_le_add ih hbin


/-- A single shift contributes at most a 1/A fraction once d exceeds the dilation-dependent threshold. -/
theorem one_shift_mass (A M T N d : Nat) (hd : 128*A*M ≤ d)
    (f : Nat → Nat) (fzero : f 0 = 0)
    (small : ∀ p, p < 2*d → 3^d*f p ≤ 2*(M*T)*2^d)
    (large : ∀ p, 2*d ≤ p → 2^d*p*f p ≤ 4*(M*T))
    (support : ∀ p, 2^(2^d/(d+1)+1) ≤ p → f p = 0) :
    A*blockSum 0 N f ≤ T := by
  let fs := fun p => if p < 2*d then f p else 0
  let fl := fun p => if p < 2*d then 0 else f p
  let J := 2^d/(d+1)+1
  have split : f = fun p => fs p + fl p := by
    funext p
    by_cases hp : p<2*d <;> simp [fs,fl,hp]
  have smult : 3^d * blockSum 0 N fs ≤ (2*d)*(2*(M*T)*2^d) := by
    have trim := blockSum_of_support N (2*d) fs (fun p hp => by simp [fs, Nat.not_lt.mpr hp])
    refine Nat.le_trans (Nat.mul_le_mul_left _ trim) (blockSum_scale_bound 0 (2*d) _ _ fs ?_)
    intro x _ hx
    have hp : x < 2*d := by omega
    simpa [fs,hp] using small x hp
  have lmult : 2^d * blockSum 0 N fl ≤ J*(4*(M*T)) := by
    have trim := blockSum_of_support N (2^J) fl (fun p hp => by simp [fl,support p hp])
    refine Nat.le_trans (Nat.mul_le_mul_left _ trim) (dyadic_bound J _ _ fl (by simp [fl,fzero]) ?_)
    intro p
    by_cases hp : p<2*d
    · simp [fl,hp]
    · simpa [fl,hp] using large p (by omega)
  have smallCoef : (2*A)*(2*d)*(2*M)*2^d ≤ 3^d := by
    apply Nat.le_of_mul_le_mul_left (c:= 16) _ (by decide)
    calc
      16*((2*A)*(2*d)*(2*M)*2^d) = ((128*A*M)*d)*2^d := by grind
      _ ≤ (d*d)*2^d := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hd)
      _ ≤ 16*3^d := quadratic_decay d
  have sbound : (2*A)*blockSum 0 N fs ≤ T := by
    apply Nat.le_of_mul_le_mul_left (c:=3^d) _ (Nat.pow_pos (by decide : 0<3))
    calc
      3^d * ((2*A)*blockSum 0 N fs) = (2*A)*(3^d*blockSum 0 N fs) := by ac_rfl
      _ ≤ (2*A)*((2*d)*(2*(M*T)*2^d)) := Nat.mul_le_mul_left _ smult
      _ = ((2*A)*(2*d)*(2*M)*2^d)*T := by ac_rfl
      _ ≤ 3^d*T := Nat.mul_le_mul_right T smallCoef
  have hJ : (d+1)*J ≤ 2*2^d := by
    have hquot := Nat.div_mul_le_self (2^d) (d+1)
    have hpow := Nat.lt_two_pow_self (n:=d)
    dsimp [J]
    rw [Nat.mul_add, Nat.mul_comm (d+1) (_ / _)]
    omega
  have largeCoef : (2*A)*4*M*J ≤ 2^d := by
    have hcoef : 2*((2*A)*4*M) ≤ d+1 := by
      calc
        _ ≤ 128*A*M := by grind
        _ ≤ d+1 := by omega
    have h := Nat.le_trans (Nat.mul_le_mul_right J hcoef) hJ
    rw [Nat.mul_assoc 2] at h
    omega
  have lbound : (2*A)*blockSum 0 N fl ≤ T := by
    apply Nat.le_of_mul_le_mul_left (c:=2^d) _ (Nat.pow_pos (by decide : 0<2))
    calc
      2^d * ((2*A)*blockSum 0 N fl) = (2*A)*(2^d*blockSum 0 N fl) := by ac_rfl
      _ ≤ (2*A)*(J*(4*(M*T))) := Nat.mul_le_mul_left _ lmult
      _ = ((2*A)*4*M*J)*T := by ac_rfl
      _ ≤ 2^d*T := Nat.mul_le_mul_right T largeCoef
  rw [split,blockSum_add,Nat.mul_add]
  rw [Nat.mul_assoc] at sbound lbound
  omega

end CarryDensity

namespace CarryDensity

private theorem scaled_block_count {p d h X count : Nat}
    (cutoff : p^(d+1) ≤ X) (raw : count ≤ (X / p^(d+1)+1)*(h+1)^d) :
    p^(d+1)*count ≤ (2*X)*(h+1)^d := by
  have budget : p^(d+1)*(X / p^(d+1)+1) ≤ 2*X := by
    have used := Nat.mul_div_le X (p^(d+1))
    rw [Nat.mul_add, Nat.mul_one]
    omega
  calc
    _ ≤ p^(d+1)*((X / p^(d+1)+1)*(h+1)^d) := Nat.mul_le_mul_left _ raw
    _ = (p^(d+1)*(X / p^(d+1)+1))*(h+1)^d := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ budget

/-- The normalized pointwise cost at any odd radix of at least three. -/
theorem point_small {p d h X count : Nat} (base : p=2*h+1) (hpos : 1 ≤ h)
    (cutoff : p^(d+1) ≤ X) (raw : count ≤ (X / p^(d+1)+1)*(h+1)^d) :
    3^d*count ≤ 2*X*2^d := by
  have pos : 0 < p := by omega
  have powpos := Nat.pow_pos (n:=d) pos
  have bb := scaled_block_count cutoff raw
  have lp : p^d ≤ p^(d+1) := Nat.pow_le_pow_right pos (by omega)
  have b := Nat.le_trans (Nat.mul_le_mul_right count lp) bb
  have digit : 3*(h+1) ≤ 2*p := by omega
  have powbound := Nat.pow_le_pow_left digit d
  simp only [Nat.mul_pow] at powbound
  apply Nat.le_of_mul_le_mul_right (c:=p^d) _ powpos
  calc
    _ = 3^d*(p^d*count) := by ac_rfl
    _ ≤ 3^d*(2*X*(h+1)^d) := Nat.mul_le_mul_left _ b
    _ = (2*X)*(3^d*(h+1)^d) := by ac_rfl
    _ ≤ (2*X)*(2^d*p^d) := Nat.mul_le_mul_left _ powbound
    _ = _ := by ac_rfl

/-- On large radices the cost keeps the additional factor 1/p.
    This denominator is essential when summing over a dyadic shell. -/
theorem point_large {p d h X count : Nat} (base : p=2*h+1) (wide : 2*d ≤ p)
    (cutoff : p^(d+1) ≤ X) (raw : count ≤ (X / p^(d+1)+1)*(h+1)^d) :
    2^d*p*count ≤ 4*X := by
  have pos : 0 < p := by omega
  have powpos := Nat.pow_pos (n:=d) pos
  have bb := scaled_block_count cutoff raw
  have digit : p+1=2*(h+1) := by omega
  have powbound := rounded_power_large p d pos wide
  rw [digit, Nat.mul_pow] at powbound
  apply Nat.le_of_mul_le_mul_right (c:=p^d) _ powpos
  calc
    _ = 2^d*(p^(d+1)*count) := by rw [Nat.pow_succ]; simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    _ ≤ 2^d*(2*X*(h+1)^d) := Nat.mul_le_mul_left _ bb
    _ = (2*X)*(2^d*(h+1)^d) := by ac_rfl
    _ ≤ (2*X)*(2*p^d) := Nat.mul_le_mul_left _ powbound
    _ = (2*2)*X*p^d := by ac_rfl
    _ = _ := by rfl

end CarryDensity

namespace CarryDensity

/-- A single explicit threshold handles all larger lengths and all positive dilations. -/
theorem cutoff_eventually (K : Nat) {M T : Nat} (hM : 0 < M)
    (hT : 2 ^ (2 ^ K) ≤ T) :
    K ≤ (M*T).log2.log2 := by
  have grow : T ≤ M*T := by
    simpa using Nat.mul_le_mul_right T (show 1 ≤ M from hM)
  have hp := Nat.pow_pos (n := 2^K) (by decide : 0 < 2)
  have lx : 2^K ≤ (M*T).log2 := (Nat.le_log2 (by omega)).2 (Nat.le_trans hT grow)
  exact (Nat.le_log2 (by have := Nat.pow_pos (n := K) (by decide : 0 < 2); omega)).2 lx

/-- The base-2 logarithm of the ambient interval is strictly below the next power of two. -/
theorem cutoff_cap (X : Nat) : X.log2 < 2 ^ (X.log2.log2+1) := by
  by_cases h : X.log2 = 0
  · simp [h]
  · exact (Nat.log2_lt h).1 (Nat.lt_succ_self _)

/-- Nonempty dyadic shells have a bounded index under the problem's prime cutoff. -/
theorem shell_index {X p j d : Nat} (Xpos : 0 < X)
    (lo : 2^j ≤ p) (cutoff : p^(d+1) ≤ X) :
    j*(d+1) ≤ X.log2 := by
  apply (Nat.le_log2 (by omega : X ≠ 0)).2
  rw [Nat.pow_mul]
  exact Nat.le_trans (Nat.pow_le_pow_left lo (d+1)) cutoff

theorem shell_range {X p j : Nat} (Xpos : 0 < X) (lo : 2^j ≤ p)
    (cutoff : p^(X.log2.log2+2) ≤ X) :
    j < 2^(X.log2.log2+1) / (X.log2.log2+2) + 1 := by
  have h := shell_index (d := X.log2.log2+1) Xpos lo cutoff
  have raw := Nat.le_trans h (Nat.le_of_lt (cutoff_cap X))
  exact Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (by omega)).2 raw)

end CarryDensity

namespace LowCarryDensity
open Finset

def eligible (B M T p : ℕ) : Prop :=
  p.Prime ∧ B < p ∧ p ^ (Nat.log 2 (Nat.log 2 (M*T)) + 2) ≤ M*T

def lowCarryGood (M t p i : ℕ) : Prop :=
  p ≤ 2*i ∨ ∃ j : ℕ, 1 ≤ j ∧ p^j ≤ 2*((M*(t+1)-1-i)/p % p^j)

noncomputable def badFiber (B M T p i : ℕ) : Finset ℕ := by
  classical
  exact (range T).filter fun t => eligible B M T p ∧ (M*(t+1)-1) % p = i ∧ ¬ lowCarryGood M t p i

theorem mem_badFiber {B M T p i t : ℕ} :
    t ∈ badFiber B M T p i ↔ t < T ∧ eligible B M T p ∧ (M*(t+1)-1) % p = i ∧ ¬ lowCarryGood M t p i := by
  classical
  simp [badFiber]

theorem badFiber_eq_empty {B M T p i : ℕ} (hp : ¬ eligible B M T p) :
    badFiber B M T p i = ∅ := by
  ext t
  simp [mem_badFiber, hp]

/-- Express the sum used by the core-only block estimate in Mathlib's notation. -/
theorem listRangeSum_eq_finsetSum (N : ℕ) (f : ℕ → ℕ) :
    ((List.range' 0 N).map f).sum = ∑ p ∈ range N, f p := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range'_1_concat, List.map_append, List.sum_append, sum_range_succ, ih]
    simp

private theorem sumNat_mono (s : Finset ℕ) (f g : ℕ → ℕ)
    (le : ∀ i ∈ s, f i ≤ g i) : (∑ i ∈ s, f i) ≤ ∑ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact Nat.add_le_add (le i (mem_insert_self _ _))
      (ih (fun j hj => le j (mem_insert_of_mem hj)))

/-- Union of all prime/shift exceptional fibers. The bound retains their separate sizes. -/
theorem lowCarry_union (k B M T : ℕ) :
    ∃ E : Finset ℕ, E ⊆ range T ∧
      E.card ≤ ∑ i ∈ range (k+1), ∑ p ∈ range (M*T+1), (badFiber B M T p i).card ∧
      ∀ t < T, t ∉ E → ∀ p : ℕ, p.Prime → B < p →
        p^(Nat.log 2 (Nat.log 2 (M*T))+2) ≤ M*T →
        ∀ i ≤ k, (M*(t+1)-1) % p = i → p ≤ 2*i ∨ ∃ j : ℕ, 1 ≤ j ∧ p^j ≤ 2*((M*(t+1)-1-i)/p % p^j) := by
  classical
  let F (i : ℕ) := (range (M*T+1)).biUnion (fun p => badFiber B M T p i)
  let E := (range (k+1)).biUnion F
  refine ⟨E, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp ht
    obtain ⟨p, _, hp⟩ := mem_biUnion.mp hi
    exact mem_range.mpr (mem_badFiber.mp hp).1
  · apply Nat.le_trans card_biUnion_le
    apply sumNat_mono
    intro i _
    exact card_biUnion_le
  · intro t ht outside p prime above cutoff i small residue
    change lowCarryGood M t p i
    apply Classical.byContradiction
    intro fail
    have ple : p ≤ M*T := Nat.le_trans (Nat.le_pow (by omega)) cutoff
    exact outside (mem_biUnion.mpr ⟨i, mem_range.mpr (by omega), mem_biUnion.mpr
      ⟨p, mem_range.mpr (by omega), mem_badFiber.mpr ⟨ht, ⟨prime, above, cutoff⟩, residue, fail⟩⟩⟩)

/-- Sum the per-shift bounds without any rounding or loss from overlaps. -/
private theorem scaled_sum (n W T : ℕ) (f : ℕ → ℕ)
    (pointwise : ∀ i < n, W*f i ≤ T) :
    W*(∑ i ∈ range n, f i) ≤ n*T := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, Nat.mul_add, Nat.succ_mul]
    exact Nat.add_le_add (ih (fun i hi => pointwise i (by omega))) (pointwise n (by omega))

/-- The complete fixed-T conclusion, ready for any per-shift count on the natural-number fibers. -/
theorem lowCarry_of_shift_budget (k B M T C : ℕ)
    (budget : ∀ i ≤ k, (C*(k+1)) *
      (((List.range' 0 (M*T+1)).map (fun p => (badFiber B M T p i).card)).sum) ≤ T) :
    ∃ E : Finset ℕ, E ⊆ range T ∧ C*E.card ≤ T ∧
      ∀ t < T, t ∉ E → ∀ p : ℕ, p.Prime → B < p →
        p^(Nat.log 2 (Nat.log 2 (M*T))+2) ≤ M*T →
        ∀ i ≤ k, (M*(t+1)-1) % p = i → p ≤ 2*i ∨ ∃ j : ℕ, 1 ≤ j ∧ p^j ≤ 2*((M*(t+1)-1-i)/p % p^j) := by
  let f (i : ℕ) := ∑ p ∈ range (M*T+1), (badFiber B M T p i).card
  have estimate := scaled_sum (k+1) (C*(k+1)) T f (by
    intro i hi
    have bound := budget i (by omega)
    rwa [listRangeSum_eq_finsetSum] at bound)
  obtain ⟨E, incl, subadd, good⟩ := lowCarry_union k B M T
  refine ⟨E, incl, ?_, good⟩
  apply Nat.le_trans (Nat.mul_le_mul_left C subadd)
  apply Nat.le_of_mul_le_mul_left (c := k+1) _ (by omega)
  simpa only [Nat.mul_comm C (k+1), Nat.mul_assoc, f] using estimate

end LowCarryDensity

namespace CarryDensity
open LowCarryDensity

private theorem seed_count {B M T p i d : ℕ} (h : ℕ) (base : p=2*h+1) (offset : i+1<M) :
    (badFiber B M T p i).card ≤ (M*T/p^(d+1)+1)*(h+1)^d := by
  classical
  let F := badFiber B M T p i
  have hbound := exceptional_positions_le M T i h d F.toList offset F.nodup_toList (by
    intro t ht
    exact (mem_badFiber.mp (Finset.mem_toList.mp ht)).1) (by
    intro t ht
    rw [← base]
    exact (mem_badFiber.mp (Finset.mem_toList.mp ht)).2.2.1) (by
    intro t ht j hj _
    have bad := (mem_badFiber.mp (Finset.mem_toList.mp ht)).2.2.2
    rw [← base]
    apply Nat.lt_of_not_ge
    intro hc
    exact bad (Or.inr ⟨j,hj,hc⟩))
  simpa [F,base] using hbound

/-- A fixed offset contributes at most one over C(k+1) of the interval. -/
theorem shift_budget {k B M T C i : ℕ} (hB : 2≤B) (hM : k+1<M) (hi : i≤k)
    (hT : 2^(2^(128*(C*(k+1))*M)) ≤ T) :
    (C*(k+1))*(((List.range' 0 (M*T+1)).map (fun p => (badFiber B M T p i).card)).sum) ≤ T := by
  classical
  let d := (M*T).log2.log2+1
  let f := fun p => (badFiber B M T p i).card
  have hMpos : 0<M := by omega
  have hTpos : 0<T := (Nat.pow_pos (by decide : 0<2)).trans_le hT
  have hXpos : 0<M*T := Nat.mul_pos hMpos hTpos
  have zeroOf : ∀ p, ¬ eligible B M T p → f p=0 := by
    intro p outside
    simp [f,badFiber_eq_empty outside]
  have bounds (p : Nat) (ep : eligible B M T p) :
      3^d*f p ≤ 2*(M*T)*2^d ∧ (2*d ≤ p → 2^d*p*f p ≤ 4*(M*T)) := by
    obtain ⟨prime,above,cut⟩ := ep
    have gt : 2<p := by omega
    obtain ⟨h,base⟩ := prime.odd_of_ne_two (by omega)
    have base' : p=2*h+1 := by omega
    have raw := seed_count (B:=B) (T:=T) (d:=d) h base' (show i+1<M by omega)
    have cutoff : p^(d+1) ≤ M*T := by simpa [d,Nat.log2_eq_log_two] using cut
    exact ⟨point_small base' (by omega) cutoff raw,fun wide => point_large base' wide cutoff raw⟩
  apply one_shift_mass (C*(k+1)) M T (M*T+1) d _ f
  · apply zeroOf
    simp [eligible]
  · intro p _
    by_cases ep : eligible B M T p
    · exact (bounds p ep).1
    · simp [zeroOf p ep]
  · intro p wide
    by_cases ep : eligible B M T p
    · exact (bounds p ep).2 wide
    · simp [zeroOf p ep]
  · intro p top
    apply zeroOf
    intro ep
    have hcut : p^((M*T).log2.log2+2) ≤ M*T := by simpa [Nat.log2_eq_log_two] using ep.2.2
    have impossible := shell_range hXpos top hcut
    exact Nat.lt_irrefl _ impossible
  · have lower := cutoff_eventually (128*(C*(k+1))*M) hMpos hT
    dsimp [d]; omega

end CarryDensity

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R3_H2_R2.H2 := by
  intro k B M hB _hk hM _hSmooth C _hC
  refine ⟨2^(2^(128*(C*(k+1))*M)), ?_⟩
  intro T hT
  apply LowCarryDensity.lowCarry_of_shift_budget
  intro i hi
  exact CarryDensity.shift_budget hB hM hi hT
