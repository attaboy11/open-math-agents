import OMAStatements.S_oeis_a104624
import QuadraticSeries

-- Problem: A104624: Expansion of exp( arcsinh( -2*x ) ) in powers of x.
-- Upstream: formal-conjectures statements/oeis-a104624.lean:0 (declaration OMA.S_oeis_a104624.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! Write the generating function as D G = A + B S with polynomials D, A, B and S^2 = P.
Differentiating S^2 = P and D G = A + B S and eliminating S and its derivative gives a first
order linear differential equation c1 G' + c0 G = r with polynomial c1, c0, r.
The recurrence is the coefficient of a power of x in this equation, beyond the degree of r. -/

namespace A104624Aux

open PowerSeries

theorem cnum (n : ℕ) [n.AtLeastTwo] :
    constantCoeff (OfNat.ofNat n : ℚ⟦X⟧) = (OfNat.ofNat n : ℚ) := map_ofNat constantCoeff n

theorem dnum (n : ℕ) [n.AtLeastTwo] : derivative ℚ (OfNat.ofNat n : ℚ⟦X⟧) = 0 := by
  rw [← Nat.cast_ofNat (R := ℚ⟦X⟧)]
  exact Derivation.map_natCast _ n

theorem key (S G : ℚ⟦X⟧) (hS : S ^ 2 = 1 + 4 * X ^ 2)
    (hG : G * (1 + (0) * S) = -2 * X + (1) * S) :
    (2 + 8 * X ^ 2) * derivative ℚ G + (-8 * X) * G = -4 := by
  have h := QuadraticSeries.ode 1 (-2 * X) 1 (1 + 4 * X ^ 2) S G hS (by simpa using hG)
  simp [pow_two, Derivation.leibniz, dnum 2, dnum 4] at h
  linear_combination h

theorem keyC (S G : ℚ⟦X⟧) (hS : S ^ 2 = 1 + 4 * X ^ 2)
    (hG : G * (1 + (0) * S) = -2 * X + (1) * S) :
    derivative ℚ G * C 2 + derivative ℚ G * X * X * C 8 +
      G * X * C (-8) =
      C (-4) := by
  have h := key S G hS hG
  simp only [map_ofNat, map_neg]
  linear_combination h

theorem rel (S G : ℚ⟦X⟧) (hS : S ^ 2 = 1 + 4 * X ^ 2)
    (hG : G * (1 + (0) * S) = -2 * X + (1) * S) (m : ℕ) :
    2 * ((m : ℚ) + 3) * coeff (m + 1 + 1 + 1) G + 8 * ((m : ℚ) + 1) * coeff (m + 1) G +
      (-8) * coeff (m + 1) G = 0 := by
  have h := congrArg (coeff (m + 1 + 1)) (keyC S G hS hG)
  simp only [map_add, PowerSeries.coeff_mul_C, PowerSeries.coeff_succ_mul_X, coeff_derivative,
    PowerSeries.coeff_C, Nat.add_one_ne_zero, ↓reduceIte] at h
  push_cast at h
  linear_combination h

theorem relE0 (S G : ℚ⟦X⟧) (hS : S ^ 2 = 1 + 4 * X ^ 2)
    (hG : G * (1 + (0) * S) = -2 * X + (1) * S) :
    4 * coeff (0 + 1 + 1) G + (-8) * coeff (0) G = 0 := by
  have h := congrArg (coeff (0 + 1)) (keyC S G hS hG)
  simp only [map_add, PowerSeries.coeff_mul_C, PowerSeries.coeff_succ_mul_X, coeff_derivative,
    PowerSeries.coeff_C, Nat.add_one_ne_zero, ↓reduceIte, PowerSeries.coeff_zero_mul_X] at h
  push_cast at h
  linear_combination h

end A104624Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a104624.main := by
  intro S G hS _ hG n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 + 1 + 1 := ⟨n - 3, by omega⟩
  have e1 : m + 1 + 1 + 1 - 1 = m + 1 + 1 := rfl
  have e2 : m + 1 + 1 + 1 - 2 = m + 1 := rfl
  have e3 : m + 1 + 1 + 1 - 3 = m := rfl
  rw [e1, e2, e3]
  cases m with
  | zero =>
    have r0 := A104624Aux.rel (S) G (by linear_combination hS)
        (by linear_combination hG) 0
    have r1 := A104624Aux.relE0 (S) G (by linear_combination hS)
        (by linear_combination hG)
    push_cast at r0 r1 ⊢
    linear_combination ((1 : ℚ) / 2) * r0 + ((1 : ℚ) / 2) * r1
  | succ m =>
    have r0 := A104624Aux.rel (S) G (by linear_combination hS)
        (by linear_combination hG) (m + 1)
    have r1 := A104624Aux.rel (S) G (by linear_combination hS)
        (by linear_combination hG) m
    push_cast at r0 r1 ⊢
    linear_combination ((1 : ℚ) / 2) * ((1) * r0 + (1) * r1)
