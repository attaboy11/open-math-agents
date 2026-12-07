import ExactResidual
import IntervalCurrent

/-! A finite column certificate gives a strictly positive rational correction on every incidence. -/

namespace ElectricalFlow.Bipartite
open Finset
variable {S T : Type*} [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]

def weight (c : S → T → ℚ) : S ⊕ T → S ⊕ T → ℚ
  | .inl s, .inr t | .inr t, .inl s => c s t
  | _, _ => 0

omit [DecidableEq S] [DecidableEq T] in
theorem div_fine (c : S → T → ℚ) (p : S ⊕ T → ℚ) (s : S) :
    div (weight c) p (.inl s) = ∑ t, c s t*(p (.inl s)-p (.inr t)) := by
  simp [div, Fintype.sum_sum_type, weight]

omit [DecidableEq S] [DecidableEq T] in
theorem div_coarse (c : S → T → ℚ) (p : S ⊕ T → ℚ) (t : T) :
    div (weight c) p (.inr t) = ∑ s, c s t*(p (.inr t)-p (.inl s)) := by
  simp [div, Fintype.sum_sum_type, weight]

def load (c : S → T → ℚ) (p : S ⊕ T → ℚ) (t : T) :=
  ∑ s, c s t*(1+(p (.inl s)-p (.inr t)))

omit [DecidableEq S] [DecidableEq T] in
theorem load_coarse (c : S → T → ℚ) (p : S ⊕ T → ℚ) (t : T) :
    load c p t = (∑ s, c s t) - div (weight c) p (.inr t) := by
  rw [div_coarse, ← sum_sub_distrib]
  exact sum_congr rfl fun s _ => by ring

omit [Fintype S] [DecidableEq S] [DecidableEq T] in
/-- The weighted-mean choice makes the trial divergence vanish on a nonempty fine row. -/
theorem mean_row_zero (v q : T → ℚ) (h : (∑ t, v t) ≠ 0) :
    (∑ t, v t*((∑ j, v j*q j)/(∑ j, v j)-q t)) = 0 := by
  simp_rw [mul_sub, sum_sub_distrib, ← sum_mul]
  field_simp
  ring

/-- The numerical premises are the minimum conductance, lower bounded trial factor,
and the total of positive column load discrepancies. The graph is required to be connected. -/
theorem of_positive_column_budget (c : S → T → ℚ) (hc : ∀ s t, 0 ≤ c s t)
    (ref : S ⊕ T) (conn : ∀ v, Relation.ReflTransGen (fun i j => 0 < weight c i j) ref v)
    (d : T → ℚ) (mass : ∑ t, d t = ∑ t, ∑ s, c s t) (p : S ⊕ T → ℚ)
    (hrow : ∀ s, ∑ t, c s t*(p (.inl s)-p (.inr t)) = 0) (C F R : ℚ) (hF : 0 ≤ F)
    (herr : R < C*F) (hbudget : ∑ t, max 0 (load c p t-d t) ≤ R)
    (hmin : ∀ s t, 0 < c s t → C ≤ c s t)
    (hlower : ∀ s t, 0 < c s t → F ≤ 1+(p (.inl s)-p (.inr t))) :
    ∃ f : S ⊕ T → ℚ,
      (∀ s, ∑ t, c s t*(f (.inl s)-f (.inr t)) = 0) ∧
      (∀ t, load c f t = d t) ∧
      (∀ s t, 0 < c s t → 0 < 1+(f (.inl s)-f (.inr t))) := by
  let b : S ⊕ T → ℚ := Sum.elim (fun _ => 0) (fun t => (∑ s, c s t)-d t)
  have hn (i j : S ⊕ T) : 0 ≤ weight c i j := by
    cases i <;> cases j <;> simp [weight, hc]
  have hs (i j : S ⊕ T) : weight c i j = weight c j i := by cases i <;> cases j <;> rfl
  have hb : ∑ i, b i = 0 := by simp [b, Fintype.sum_sum_type, sum_sub_distrib, mass]
  have hl (s : S) : div (weight c) p (.inl s) = 0 := (div_fine c p s).trans (hrow s)
  have sumcols : (∑ t, div (weight c) p (.inr t)) = 0 := by
    have H := sum_div (weight c) hs p
    simpa [Fintype.sum_sum_type, hl] using H
  have hres : (∑ t, (load c p t-d t)) = 0 := by
    simp_rw [load_coarse, sum_sub_distrib]
    rw [sumcols,mass]
    ring
  have col (t : T) : div (weight c) p (.inr t) - b (.inr t) = -(load c p t-d t) := by
    simp only [b,Sum.elim_inr,load_coarse]
    ring
  have hbound : ∑ i, max 0 (div (weight c) p i-b i) ≤ R := by
    rw [Fintype.sum_sum_type]
    simp only [hl, b, Sum.elim_inl, sub_zero, max_self, sum_const_zero, zero_add]
    change (∑ t, max 0 (div (weight c) p (.inr t)-b (.inr t))) ≤ R
    simp_rw [col]
    rw [Interval.positive_supply_neg univ (fun t => load c p t-d t) hres]
    exact hbudget
  let inc : S ⊕ T → S ⊕ T → Prop := fun i j => match i,j with
    | .inl s, .inr t => 0 < c s t
    | _, _ => False
  have hC (i j : S ⊕ T) (h : inc i j) : C ≤ weight c i j := by
    cases i with
    | inl s => cases j with
               | inl _ => contradiction
               | inr t => exact hmin s t h
    | inr _ => cases j <;> contradiction
  have hFactor (i j : S ⊕ T) (h : inc i j) : F ≤ 1+(p i-p j) := by
    cases i with
    | inl s => cases j with
               | inl _ => contradiction
               | inr t => exact hlower s t h
    | inr _ => cases j <;> contradiction
  obtain ⟨f, hf, hpositive⟩ := ExactCertificate.positive_exact_factors
    (weight c) hn hs ref conn b hb p inc C F R hF herr hbound hC hFactor
  refine ⟨f, fun s => (div_fine c f s).symm.trans (hf (.inl s)), ?_, ?_⟩
  · intro t
    rw [load_coarse, hf]
    dsimp [b]
    ring
  · exact fun s t ht => hpositive (.inl s) (.inr t) ht

omit [DecidableEq S] [DecidableEq T] in
/-- Recover the registered row mean from the zero-divergence equation, so the certificate
only needs to expose the coarse potential. This lemma concerns the positive supported rows. -/
theorem extract_coarse_potential (c : S → T → ℚ) (W : S → ℚ) (d : T → ℚ)
    (hW : ∀ s, W s ≠ 0) (hm : ∀ s, ∑ t, c s t = W s) (f : S ⊕ T → ℚ)
    (hf : ∀ s, ∑ t, c s t*(f (.inl s)-f (.inr t)) = 0) (hd : ∀ t, load c f t = d t)
    (he : ∀ s t, 0 < c s t → 0 < 1+(f (.inl s)-f (.inr t))) :
    ∃ q : T → ℚ,
      (∀ s t, 0 < c s t → q t ≤ 1+(∑ j, c s j*q j)/W s) ∧
      (∀ t, (∑ s, c s t*(1+(∑ j, c s j*q j)/W s-q t)) = d t) := by
  have eqmean (s : S) : f (.inl s) = (∑ j, c s j*f (.inr j))/W s := by
    have h := hf s
    simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, hm] at h
    apply (eq_div_iff (hW s)).2
    linarith [mul_comm (W s) (f (.inl s))]
  refine ⟨fun t => f (.inr t), ?_, ?_⟩
  · intro s t hst
    rw [← eqmean]
    linarith [he s t hst]
  · intro t
    simp_rw [← eqmean]
    simpa only [load, ← add_sub_assoc] using hd t

end ElectricalFlow.Bipartite
