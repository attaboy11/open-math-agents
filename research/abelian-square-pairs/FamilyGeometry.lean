import Mathlib

/-!
# Geometry of the proposed exceptional patterns for OEIS A268084

Coordinates are integers relative to the center of the omitted pair or
plateau. Heights are the running excess of one letter over the other,
translated to vanish on the central pair or plateau. See Families.md.
These lemmas concern the coordinates themselves.
-/

namespace PairCount

/-- The graph rises with slope 1 to the turning point at 2b and descends
with slope -1. -/
def tent (b s : ℤ) : ℤ := min s (4*b-s)

lemma tent_turn {b l m r : ℤ} (hl : l < 2*b) (hr : 2*b < r)
    (hm : l+r = 2*m) : tent b l + tent b r ≠ 2*tent b m := by
  unfold tent
  omega

private lemma tent_cross_left {a b l m r : ℤ}
    (_ha : 0 ≤ a) (_hb : 0 ≤ b) (hl : l ≤ 2*(a+b)) (hr : 0 ≤ r)
    (hm : 0 ≤ m) (he : l-r-2 = 2*m) :
    tent b l + tent a r ≠ 2*tent b m := by
  unfold tent
  omega

/-- The two tents of P . P viewed outward from the central gap.
The value at zero is unused since that midpoint is omitted. -/
def doubleTent (a b i : ℤ) : ℤ :=
  if i < 0 then tent b (-i-1) else tent a (i-1)

theorem double_tent_cross {a b l m r : ℤ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hl : -(2*(a+b)+1) ≤ l) (hn : l < 0)
    (hp : 0 < r) (hr : r ≤ 2*(a+b)+1)
    (hm : m ≠ 0) (he : l+r = 2*m) :
    doubleTent a b l + doubleTent a b r ≠ 2*doubleTent a b m := by
  simp only [doubleTent,if_pos hn,if_neg (by omega : ¬r<0)]
  by_cases h : m < 0
  · rw [if_pos h]
    exact tent_cross_left ha hb (by omega) (by omega) (by omega) (by omega)
  · rw [if_neg h,add_comm]
    exact tent_cross_left hb ha (by omega) (by omega) (by omega) (by omega)

/-- The two slopes of +^a .^t +^a joined by a plateau of width 2t. -/
def plateau (t i : ℤ) : ℤ := min 0 (i+t) + max 0 (i-t)

theorem plateau_cross {t l m r : ℤ} (ht : 0 < t) (hl : l ≤ -t)
    (hr : t ≤ r) (hm : m ≠ 0) (he : l+r = 2*m) :
    plateau t l + plateau t r ≠ 2*plateau t m := by
  unfold plateau
  omega

theorem plateau_one_turn {t l m r : ℤ} (ht : 0 < t)
    (h : (l < -t ∧ -t < r ∧ r ≤ t) ∨ (-t ≤ l ∧ l < t ∧ t < r))
    (he : l+r = 2*m) :
    plateau t l + plateau t r ≠ 2*plateau t m := by
  unfold plateau
  omega

end PairCount

#print axioms PairCount.tent_turn
#print axioms PairCount.double_tent_cross
#print axioms PairCount.plateau_cross
#print axioms PairCount.plateau_one_turn
