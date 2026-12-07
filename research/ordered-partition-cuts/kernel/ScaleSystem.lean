import SupportExtension

namespace ElectricalFlow.SupportExtension
open Finset
open scoped Classical

variable {S T : Type*} [Fintype S] [Fintype T]

omit [Fintype S] in
/-- Common scaling also scales every conditional conductance, including a zero row. -/
theorem coeff_scale (g : ℚ) (hg : g ≠ 0) (w : S → ℚ) (v : T → ℚ) (e : S → T → Prop)
    (s : S) (t : T) :
    coeff (fun s => g*w s) (fun t => g*v t) e s t = g*coeff w v e s t := by
  have term (i : T) : (if e s i then g*v i else 0) = g*(if e s i then v i else 0) := by
    split <;> simp
  by_cases h : e s t
  · simp only [coeff,if_pos h,term,← mul_sum,div_eq_mul_inv,mul_inv_rev]
    calc
      _ = (g*g⁻¹)*(g*(w s*v t*(∑ x, if e s x then v x else 0)⁻¹)) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hg,one_mul]
  · simp [coeff,h]

/-- Rescaling all masses by a common positive factor preserves the complete clipped
flow condition with the identical clipping multiplier and the identical voltage. -/
theorem scale_system (g : ℚ) (hg : 0 < g) (w : S → ℚ) (v : T → ℚ) (e : S → T → Prop) :
    system w v e → system (fun s => g*w s) (fun t => g*v t) e := by
  let C := coeff w v e
  let C' := coeff (fun s => g*w s) (fun t => g*v t) e
  have eqc (s : S) (t : T) : C' s t = g*C s t := coeff_scale g hg.ne' w v e s t
  rintro ⟨mu,hmu,q,hfac,hcol⟩
  let M (s : S) := (∑ t, C s t*q t)/w s
  let M' (s : S) := (∑ t, C' s t*q t)/(g*w s)
  have eqm (s : S) : M' s = M s := by
    simp only [M',M,eqc,mul_assoc,← mul_sum]
    exact mul_div_mul_left _ _ hg.ne'
  change (∀ s t, e s t → q t ≤ 1+M s) at hfac
  change (∀ t, (∑ s, C s t*(1+M s-q t)) = min (v t) (mu*∑ s,C s t)) at hcol
  refine ⟨mu,hmu,q,?_,?_⟩
  · intro s t h
    change q t ≤ 1+M' s
    rw [eqm]
    exact hfac s t h
  · intro t
    change (∑ s, C' s t*(1+M' s-q t)) = min (g*v t) (mu*∑ s,C' s t)
    simp only [eqm,eqc,mul_assoc,← mul_sum]
    rw [hcol, mul_left_comm mu g, mul_min_of_nonneg _ _ hg.le]

theorem scale_system_iff (g : ℚ) (hg : 0<g) (w : S → ℚ) (v : T → ℚ) (e : S → T → Prop) :
    system (fun s => g*w s) (fun t => g*v t) e ↔ system w v e := by
  refine ⟨?_,scale_system g hg w v e⟩
  intro h
  have hh := scale_system g⁻¹ (inv_pos.mpr hg) _ _ _ h
  simpa only [← mul_assoc, inv_mul_cancel₀ hg.ne',one_mul] using hh

end ElectricalFlow.SupportExtension
