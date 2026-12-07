import NetworkExistence

/-! Integer interval arithmetic and finite residual enclosures for a rational electrical-flow certificate. -/

namespace ElectricalFlow.Interval
open Finset

/-- Euclidean division gives a faithful lower and upper enclosure even for negative voltages. -/
theorem ediv_enclosure (x den : ℤ) (h : 0 < den) :
    (((x/den : ℤ) : ℚ) ≤ (x:ℚ)/(den:ℚ)) ∧
      (x:ℚ)/(den:ℚ) < ((x/den : ℤ) : ℚ)+1 := by
  have hq : (0:ℚ) < den := by exact_mod_cast h
  constructor
  · apply (le_div_iff₀ hq).2
    exact_mod_cast Int.ediv_mul_le x (ne_of_gt h)
  · apply (div_lt_iff₀ hq).2
    exact_mod_cast Int.lt_ediv_add_one_mul_self x h

/-- A positive weighted mean stays above any common lower bound. -/
theorem weighted_mean_lower {T : Type*} (ts : Finset T) (v q : T → ℚ) (lo : ℚ)
    (hn : ∀ t ∈ ts, 0 ≤ v t) (hlo : ∀ t ∈ ts, lo ≤ q t) (hpos : 0 < ∑ t ∈ ts, v t) :
    lo ≤ (∑ t ∈ ts, v t * q t)/(∑ t ∈ ts, v t) := by
  apply (le_div_iff₀ hpos).2
  rw [mul_sum]
  exact sum_le_sum fun i hi => by
    rw [mul_comm lo]
    exact mul_le_mul_of_nonneg_left (hlo i hi) (hn i hi)

/-- A single maximum and minimum per row suffice to certify every trial factor in that row. -/
theorem factor_lower {T : Type*} (s : Finset T) (v q : T → ℚ) (lo hi D : ℚ) (t : T)
    (hv : ∀ t ∈ s, 0 ≤ v t) (hl : ∀ t ∈ s, lo ≤ q t) (hu : q t ≤ hi)
    (hZ : 0 < ∑ t ∈ s, v t) (hD : 0 < D) :
    1-(hi-lo)/D ≤ 1+((∑ t ∈ s, v t*q t)/(∑ t ∈ s, v t)-q t)/D := by
  have hm := weighted_mean_lower s v q lo hv hl hZ
  rw [sub_eq_add_neg, ← neg_div]
  exact add_le_add_right (div_le_div_of_nonneg_right (by linarith) hD.le) 1

/-- Product enclosures require only a nonnegative true weight and a nonnegative upper factor. -/
theorem edge_load_upper {c cu f fu : ℚ} (hc : 0 ≤ c) (hcU : c ≤ cu)
    (hfU : f ≤ fu) (hfu : 0 ≤ fu) : c*f ≤ cu*fu :=
  (mul_le_mul_of_nonneg_left hfU hc).trans (mul_le_mul_of_nonneg_right hcU hfu)

/-- A rounded-down conductance sum yields a rounded-down clipped column demand. -/
theorem demand_lower {mu v lo actual lower : ℚ} (hv : 0 ≤ v) (hm : 0 ≤ mu)
    (hlo : lo ≤ actual) (hlower : lower ≤ min 1 (mu*lo)) :
    v*lower ≤ min v (mu*(v*actual)) := by
  apply le_min
  · simpa using mul_le_mul_of_nonneg_left (hlower.trans (min_le_left ..)) hv
  · calc
      v*lower ≤ v*(mu*lo) := mul_le_mul_of_nonneg_left (hlower.trans (min_le_right ..)) hv
      _ ≤ v*(mu*actual) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlo hm) hv
      _ = _ := by ring

/-- The checker can sum clipped integer residuals after bounding each exact column from above. -/
theorem residual_upper {S T : Type*} (rows : T → Finset S) (cols : Finset T)
    (load : S → T → ℚ) (demand : T → ℚ) (U : S → T → ℤ) (B : T → ℤ) (scale : ℚ)
    (hscale : 0 ≤ scale)
    (hu : ∀ t ∈ cols, ∀ s ∈ rows t, scale*load s t ≤ (U s t:ℚ))
    (hb : ∀ t ∈ cols, (B t:ℚ) ≤ scale*demand t) :
    scale*(∑ t ∈ cols, max 0 ((∑ s ∈ rows t, load s t)-demand t)) ≤
      ((∑ t ∈ cols, max 0 ((∑ s ∈ rows t, U s t)-B t) : ℤ) : ℚ) := by
  push_cast
  rw [mul_sum]
  apply sum_le_sum
  intro t ht
  rw [mul_max_of_nonneg _ _ hscale, mul_zero, mul_sub, mul_sum]
  exact max_le_max le_rfl (sub_le_sub (sum_le_sum (hu t ht)) (hb t ht))

/-- For a balanced discrepancy, checking positive load error works for either divergence convention. -/
theorem positive_supply_neg {T : Type*} (s : Finset T) (r : T → ℚ) (h : ∑ t ∈ s, r t = 0) :
    (∑ t ∈ s, max 0 (-r t)) = ∑ t ∈ s, max 0 (r t) := by
  have scalar (a : ℚ) : max 0 a - max 0 (-a) = a := by
    rcases le_total 0 a with ha|ha <;> simp [ha]
  have hs : (∑ t ∈ s, max 0 (r t)) - (∑ t ∈ s, max 0 (-r t)) = 0 := by
    simpa only [← sum_sub_distrib, scalar] using h
  linarith

end ElectricalFlow.Interval
