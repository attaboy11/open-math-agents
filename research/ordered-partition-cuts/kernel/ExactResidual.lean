import NetworkExistence

/-! Clearing the common denominator in the positive-residual certificate for an ordered-partition network. -/

namespace ElectricalFlow.ExactCertificate
open Finset

/-- Natural truncated subtraction implements the positive part of a signed rational difference. -/
theorem cast_sub_pos (a b : ℕ) : ((a-b : ℕ) : ℚ) = max 0 ((a:ℚ)-(b:ℚ)) := by
  by_cases h : b ≤ a
  · rw [Nat.cast_sub h, max_eq_right (sub_nonneg.mpr (by exact_mod_cast h))]
  · rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero, max_eq_left]
    exact sub_nonpos.mpr (by exact_mod_cast (show a ≤ b by omega))

/-- One exact scaled column load, allowing an integer shift of all potentials into [0,D]. -/
theorem scaled_load {S : Type*} (rows : Finset S) (A B : S → ℕ)
    (D L q v muD : ℕ) (hD : 0 < D) (hL : 0 < L) (hq : q ≤ D) :
    ((D:ℚ)*L^2*muD) * (∑ s ∈ rows,
      ((v:ℚ)*A s/L) * (1+((B s:ℚ)-q*L)/(D*L))) =
    ((v*muD*(∑ s ∈ rows, A s*((D-q)*L+B s)) : ℕ) : ℚ) := by
  push_cast [Nat.cast_sub hq]
  rw [mul_sum, mul_sum]
  apply sum_congr rfl
  intro s hs
  have hDr : (D:ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  have hLr : (L:ℚ) ≠ 0 := by exact_mod_cast hL.ne'
  field_simp
  ring

/-- The minimum defining demand can be taken after clearing its positive denominators. -/
theorem scaled_demand (D L v muN muD sumA : ℕ) (hL : 0 < L) (hm : 0 < muD) :
    ((D:ℚ)*L^2*muD) * min (v:ℚ) ((muN:ℚ)/muD * ((v:ℚ)*sumA/L)) =
    ((v*(D*L*min (muD*L) (muN*sumA)) : ℕ) : ℚ) := by
  push_cast
  have hLr : (L:ℚ) ≠ 0 := by exact_mod_cast hL.ne'
  have hmr : (muD:ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [mul_min_of_nonneg _ _ (by positivity)]
  rw [mul_min_of_nonneg _ _ (by positivity), mul_min_of_nonneg _ _ (by positivity)]
  congr 1 <;> field_simp

/-- The scaled positive true load discrepancy equals exactly the integer stored by the checker. -/
theorem scaled_positive_residual {S : Type*} (rows : Finset S) (A B : S → ℕ)
    (D L q v muN muD : ℕ) (hD : 0 < D) (hL : 0 < L) (hq : q ≤ D) (hm : 0 < muD) :
    ((D:ℚ)*L^2*muD) * max 0
       ((∑ s ∈ rows, ((v:ℚ)*A s/L) * (1+((B s:ℚ)-q*L)/(D*L))) -
        min (v:ℚ) ((muN:ℚ)/muD * ((v:ℚ)*(∑ s ∈ rows, (A s:ℚ))/L))) =
    ((v*(muD*(∑ s ∈ rows, A s*((D-q)*L+B s)) -
       D*L*min (muD*L) (muN*(∑ s ∈ rows, A s))) : ℕ) : ℚ) := by
  rw [mul_max_of_nonneg _ _ (by positivity), mul_zero, mul_sub, scaled_load rows A B D L q v muD hD hL hq]
  have hd := scaled_demand D L v muN muD (∑ s ∈ rows, A s) hL hm
  push_cast only [Nat.cast_sum] at hd
  rw [hd, ← cast_sub_pos]
  congr 1
  simp only [Nat.mul_sub, Nat.mul_assoc]

/-- Strict lower bounds on the unsigned candidate factors and on conductances turn a bound
on positive divergence discrepancy into strict positivity of all specified directed factors. -/
theorem positive_exact_factors {V : Type*} [Fintype V] [DecidableEq V]
    (w : V → V → ℚ) (hn : ∀ i j, 0 ≤ w i j) (hs : ∀ i j, w i j = w j i)
    (ref : V) (conn : ∀ v, Relation.ReflTransGen (fun i j => 0 < w i j) ref v)
    (b : V → ℚ) (hb : ∑ i, b i = 0) (p : V → ℚ) (inc : V → V → Prop)
    (C F R : ℚ) (hF : 0 ≤ F) (hR : R < C*F)
    (hbound : ∑ i, max 0 (div w p i - b i) ≤ R)
    (hc : ∀ i j, inc i j → C ≤ w i j)
    (hf : ∀ i j, inc i j → F ≤ 1+(p i-p j)) :
    ∃ f : V → ℚ, (∀ i, div w f i = b i) ∧ ∀ i j, inc i j → 0 < 1+(f i-f j) := by
  obtain ⟨f,he,her⟩ := verified_voltage w hn hs ref conn b hb p
  refine ⟨f,he,?_⟩
  intro i j hij
  by_contra! hbad
  have hdelta : F ≤ (p i-p j)-(f i-f j) := by linarith [hf i j hij]
  have hle : C*F ≤ w i j*|(p i-p j)-(f i-f j)| :=
    (mul_le_mul_of_nonneg_right (hc i j hij) hF).trans
      (mul_le_mul_of_nonneg_left (hdelta.trans (le_abs_self _)) (hn i j))
  exact (not_lt_of_ge (hle.trans ((her i j).trans hbound))) hR

end ElectricalFlow.ExactCertificate
