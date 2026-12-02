import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
A common generating-function calculation in @ivillar's merged OEIS proofs,
including A025577 and A226316. All identities retain polynomial factors and
remain usable when a denominator has zero constant coefficient.
-/

namespace QuadraticSeries

theorem rationalize {R : Type*} [CommRing R] (c e a b p s g : R)
    (hs : s ^ 2 = p) (hg : (c + e * s) * g = a + b * s) :
    (c ^ 2 - e ^ 2 * p) * g = (a * c - b * e * p) + (b * c - a * e) * s := by
  calc
    _ = (c - e * s) * ((c + e * s) * g) := by rw [← hs]; ring
    _ = _ := by rw [hg, ← hs]; ring

theorem eliminate {R : Type*} [CommRing R] (d a b p s g dd da db dp ds dg : R)
    (hs : s ^ 2 = p) (hg : d * g = a + b * s)
    (hs' : 2 * s * ds = dp) (hg' : dd * g + d * dg = da + db * s + b * ds) :
    (2 * p * b * d) * dg + (2 * p * b * dd - (2 * p * db + b * dp) * d) * g =
    2 * p * b * da - (2 * p * db + b * dp) * a := by
  have h₁ : d * g - a = b * s := by rw [hg]; ring
  have h₂ : dd * g + d * dg - da = db * s + b * ds := by rw [hg']; ring
  have h : 2 * p * b * (dd * g + d * dg - da) -
      (2 * p * db + b * dp) * (d * g - a) = 0 := by
    rw [h₁, h₂, ← hs, ← hs']
    ring
  linear_combination h

open PowerSeries

theorem ode (d a b p s g : ℚ⟦X⟧)
    (hs : s ^ 2 = p) (hg : d * g = a + b * s) :
    (2 * p * b * d) * derivative ℚ g +
      (2 * p * b * derivative ℚ d - (2 * p * derivative ℚ b + b * derivative ℚ p) * d) * g =
      2 * p * b * derivative ℚ a - (2 * p * derivative ℚ b + b * derivative ℚ p) * a := by
  apply eliminate d a b p s g _ _ _ _ (derivative ℚ s) _ hs hg
  · have h := congrArg (derivative ℚ) hs
    simp only [pow_two, Derivation.leibniz, smul_eq_mul] at h
    linear_combination h
  · have h := congrArg (derivative ℚ) hg
    simp only [map_add, Derivation.leibniz, smul_eq_mul] at h
    linear_combination h

end QuadraticSeries

#print axioms QuadraticSeries.rationalize
#print axioms QuadraticSeries.eliminate
#print axioms QuadraticSeries.ode
