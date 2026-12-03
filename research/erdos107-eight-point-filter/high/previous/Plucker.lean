import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace GapProducts

/-- Twice the signed area of an affine triangle. -/
def area (a b c : ℝ × ℝ) : ℝ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

/-- The three-term Plücker relation on four vectors based at the same point. -/
theorem pivot_plucker (p a b c d : ℝ × ℝ) :
    area p a b * area p c d - area p a c * area p b d +
      area p a d * area p b c = 0 := by
  unfold area
  ring

/-- The sum of logs of the absolute factors in a nonzero product. -/
noncomputable def logPair (a b : ℝ) : ℝ := Real.log |a| + Real.log |b|

theorem logPair_eq (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    logPair a b = Real.log |a * b| := by
  rw [abs_mul, Real.log_mul (abs_ne_zero.mpr ha) (abs_ne_zero.mpr hb)]
  rfl

/-- Each strictly positive summand in a sum of two products is strictly smaller
than their sum. Taking logarithms makes the comparison additive in the factors. -/
theorem logPair_lt_of_split {a b c d e f : ℝ}
    (hp : 0 < a * b) (hq : 0 < c * d) (h : a * b + c * d = e * f) :
    logPair a b < logPair e f ∧ logPair c d < logPair e f := by
  have hr : 0 < e * f := h ▸ add_pos hp hq
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hp.ne'
  obtain ⟨hc,hd⟩ := mul_ne_zero_iff.mp hq.ne'
  obtain ⟨he,hf⟩ := mul_ne_zero_iff.mp hr.ne'
  rw [logPair_eq _ _ ha hb, logPair_eq _ _ hc hd, logPair_eq _ _ he hf,
      abs_of_pos hp, abs_of_pos hq, abs_of_pos hr]
  exact ⟨Real.strictMonoOn_log hp hr (by linarith), Real.strictMonoOn_log hq hr (by linarith)⟩

/-- In a zero sum with two products of one sign and one of the opposite sign,
the oppositely signed product dominates each of the other two in log magnitude. -/
theorem logPair_lt_of_signed_sum {a b c d e f : ℝ}
    (hzero : a*b + c*d + e*f = 0)
    (hs : (0 < a*b ∧ 0 < c*d) ∨ (a*b < 0 ∧ c*d < 0)) :
    logPair a b < logPair e f ∧ logPair c d < logPair e f := by
  rcases hs with ⟨hp,hq⟩ | ⟨hp,hq⟩
  · have h : a*b+c*d = (-e)*f := by linarith
    simpa [logPair] using logPair_lt_of_split hp hq h
  · have h : (-a)*b+(-c)*d=e*f := by linarith
    simpa [logPair] using logPair_lt_of_split
      (show 0 < (-a)*b by linarith) (show 0 < (-c)*d by linarith) h

@[simp] theorem logPair_neg_left (a b : ℝ) : logPair (-a) b = logPair a b := by simp [logPair]

/-- A single quartic strict inequality on four factors is enough to detect
when the two smaller signed products belong to the same side of a pivot relation. -/
theorem logPair_lt_of_product_pos {a b c d e f : ℝ}
    (hzero : a*b + c*d + e*f = 0) (hs : 0 < (a*b)*(c*d)) :
    logPair a b < logPair e f ∧ logPair c d < logPair e f :=
  logPair_lt_of_signed_sum hzero (mul_pos_iff.mp hs)

end GapProducts
