import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace AngularCovers

def sameSide (a b : ℝ) : Prop := (0 < a ∧ 0 < b) ∨ (a < 0 ∧ b < 0)

private theorem failSide {a b : ℝ} (h : ¬sameSide a b) :
    (a ≤ 0 ∧ 0 ≤ b) ∨ (0 ≤ a ∧ b ≤ 0) := by
  rcases lt_trichotomy a 0 with ha | ha | ha
  · exact Or.inl ⟨ha.le, le_of_not_gt (fun hb => h (Or.inr ⟨ha, hb⟩))⟩
  · by_cases hb : 0 ≤ b
    · exact Or.inl ⟨ha.le, hb⟩
    · exact Or.inr ⟨ha.ge, le_of_not_ge hb⟩
  · exact Or.inr ⟨ha.le, le_of_not_gt (fun hb => h (Or.inl ⟨ha, hb⟩))⟩

/-- The two neighbors in each listed convex hexagon at source label 0. -/
theorem center_0 (u v : ℝ) (hn : u ≠ 0 ∨ v ≠ 0) :
    sameSide ((5992 : ℝ)*u-(10 : ℝ)*v) ((1321 : ℝ)*u-(7 : ℝ)*v) ∨
    sameSide ((147 : ℝ)*u-(1 : ℝ)*v) ((-1480 : ℝ)*u-(22 : ℝ)*v) := by
  by_contra h
  simp only [not_or] at h
  rcases h with ⟨h0,h1⟩
  rcases failSide h0 with ⟨a0, b0⟩ | ⟨a0, b0⟩ <;>
  rcases failSide h1 with ⟨a1, b1⟩ | ⟨a1, b1⟩
  all_goals
    rcases hn with hu | hv
    · rcases lt_or_gt_of_ne hu with hd | hd <;> linarith
    · rcases lt_or_gt_of_ne hv with hd | hd <;> linarith

/-- The two neighbors in each listed convex hexagon at source label 9. -/
theorem center_5 (u v : ℝ) (hn : u ≠ 0 ∨ v ≠ 0) :
    sameSide ((-395 : ℝ)*u-(-2 : ℝ)*v) ((2870 : ℝ)*u-(2 : ℝ)*v) ∨
    sameSide ((3292 : ℝ)*u-(3 : ℝ)*v) ((-1762 : ℝ)*u-(19 : ℝ)*v) ∨
    sameSide ((-2239 : ℝ)*u-(17 : ℝ)*v) ((-202 : ℝ)*u-(-1 : ℝ)*v) := by
  by_contra h
  simp only [not_or] at h
  rcases h with ⟨h0,h1,h2⟩
  rcases failSide h0 with ⟨a0, b0⟩ | ⟨a0, b0⟩ <;>
  rcases failSide h1 with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;>
  rcases failSide h2 with ⟨a2, b2⟩ | ⟨a2, b2⟩
  all_goals
    rcases hn with hu | hv
    · rcases lt_or_gt_of_ne hu with hd | hd <;> linarith
    · rcases lt_or_gt_of_ne hv with hd | hd <;> linarith

/-- The two neighbors in each listed convex hexagon at source label 10. -/
theorem center_6 (u v : ℝ) (hn : u ≠ 0 ∨ v ≠ 0) :
    sameSide ((-1406 : ℝ)*u-(1 : ℝ)*v) ((-5992 : ℝ)*u-(-10 : ℝ)*v) ∨
    sameSide ((77 : ℝ)*u-(4 : ℝ)*v) ((-984 : ℝ)*u-(2 : ℝ)*v) := by
  by_contra h
  simp only [not_or] at h
  rcases h with ⟨h0,h1⟩
  rcases failSide h0 with ⟨a0, b0⟩ | ⟨a0, b0⟩ <;>
  rcases failSide h1 with ⟨a1, b1⟩ | ⟨a1, b1⟩
  all_goals
    rcases hn with hu | hv
    · rcases lt_or_gt_of_ne hu with hd | hd <;> linarith
    · rcases lt_or_gt_of_ne hv with hd | hd <;> linarith

/-- The two neighbors in each listed convex hexagon at source label 14. -/
theorem center_9 (u v : ℝ) (hn : u ≠ 0 ∨ v ≠ 0) :
    sameSide ((-6592 : ℝ)*u-(12 : ℝ)*v) ((-1061 : ℝ)*u-(-2 : ℝ)*v) ∨
    sameSide ((-1483 : ℝ)*u-(-3 : ℝ)*v) ((-77 : ℝ)*u-(-4 : ℝ)*v) := by
  by_contra h
  simp only [not_or] at h
  rcases h with ⟨h0,h1⟩
  rcases failSide h0 with ⟨a0, b0⟩ | ⟨a0, b0⟩ <;>
  rcases failSide h1 with ⟨a1, b1⟩ | ⟨a1, b1⟩
  all_goals
    rcases hn with hu | hv
    · rcases lt_or_gt_of_ne hu with hd | hd <;> linarith
    · rcases lt_or_gt_of_ne hv with hd | hd <;> linarith

end AngularCovers
#print axioms AngularCovers.center_0
#print axioms AngularCovers.center_5
#print axioms AngularCovers.center_6
#print axioms AngularCovers.center_9
