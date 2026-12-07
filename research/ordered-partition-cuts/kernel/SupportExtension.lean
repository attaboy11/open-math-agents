import RegisteredCuts

/-! Restriction to the supported shapes for the registered clipped electrical flow formula. -/

namespace ElectricalFlow.SupportExtension
open Finset
open scoped Classical
variable {S T : Type*} [Fintype S] [Fintype T]

private theorem supported_sum {I : Type*} [Fintype I] (P : I → Prop) [DecidablePred P] (f : I → ℚ)
    (h : ∀ i, ¬P i → f i = 0) : (∑ i, f i) = ∑ i : Subtype P, f i.val := by
  rw [← Fintype.sum_subtype_add_sum_subtype P f]
  simp [fun z : Subtype (fun x => ¬P x) => h z.val z.property]

noncomputable def coeff (w : S → ℚ) (v : T → ℚ) (e : S → T → Prop) (s : S) (t : T) : ℚ :=
  if e s t then w s*v t/(∑ u, if e s u then v u else 0) else 0

noncomputable def system (w : S → ℚ) (v : T → ℚ) (e : S → T → Prop) : Prop :=
  let c := coeff w v e
  let m (q : T → ℚ) (s : S) := (∑ t, c s t*q t)/w s
  ∃ μ : ℚ, 1 ≤ μ ∧ ∃ q : T → ℚ, (∀ s t, e s t → q t ≤ 1+m q s) ∧
    ∀ t, (∑ s, c s t*(1+m q s-q t)) = min (v t) (μ * ∑ s, c s t)

set_option linter.unusedSectionVars false in
theorem extend (P : S → Prop) (Q : T → Prop) [DecidablePred P] [DecidablePred Q]
    (w : S → ℚ) (v : T → ℚ) (e : S → T → Prop)
    (hinc : ∀ s t, e s t → P s ∧ Q t) (hv : ∀ t, 0 ≤ v t) :
    system (fun s : Subtype P => w s.val) (fun t : Subtype Q => v t.val)
      (fun s t => e s.val t.val) → system w v e := by
  let C := coeff w v e
  let C' := coeff (fun s : Subtype P => w s.val) (fun t : Subtype Q => v t.val)
    (fun s t => e s.val t.val)
  have coff (s : S) (t : T) (h : ¬e s t) : C s t = 0 := by simp [C,coeff,h]
  have outsideS (s : S) (hs : ¬P s) (t : T) : C s t = 0 :=
    coff s t (fun he => hs (hinc s t he).1)
  have outsideT (s : S) (t : T) (ht : ¬Q t) : C s t = 0 :=
    coff s t (fun he => ht (hinc s t he).2)
  have same (s : Subtype P) (t : Subtype Q) : C s.val t.val = C' s t := by
    have heq := supported_sum Q (fun u => if e s.val u then v u else 0)
      (fun u hu => if_neg (fun he => hu (hinc s.val u he).2))
    simp only [C,C',coeff,heq]
  rintro ⟨mu,hmu,q,hfac,hcol⟩
  let qext (t : T) := if ht : Q t then q ⟨t,ht⟩ else 0
  have qe (t : Subtype Q) : qext t.val = q t := by simp [qext,t.property]
  let M s := (∑ t, C s t*qext t)/w s
  let M' (s : Subtype P) := (∑ t, C' s t*q t)/w s.val
  have mean (s : Subtype P) : M s.val = M' s := by
    have heq := supported_sum Q (fun t => C s.val t*qext t)
      (fun t ht => by rw [outsideT _ _ ht,zero_mul])
    simp only [M,M',heq,same,qe]
  change (∀ s t, e s.val t.val → q t ≤ 1+M' s) at hfac
  change (∀ t, (∑ s, C' s t*(1+M' s-q t)) = min (v t.val) (mu*∑ s,C' s t)) at hcol
  refine ⟨mu,hmu,qext,?_,?_⟩
  · intro s t h
    obtain ⟨hs,ht⟩ := hinc s t h
    change qext t ≤ 1+M s
    exact (qe ⟨t,ht⟩).trans_le ((hfac ⟨s,hs⟩ ⟨t,ht⟩ h).trans_eq (by rw [← mean]))
  · intro t
    change (∑ s, C s t*(1+M s-qext t)) = min (v t) (mu*∑ s,C s t)
    by_cases ht : Q t
    · have heq := supported_sum P (fun s => C s t*(1+M s-qext t))
        (fun s hs => by rw [outsideS _ hs _,zero_mul])
      have heq' := supported_sum P (fun s => C s t) (fun s hs => outsideS _ hs _)
      rw [heq,heq']
      change (∑ s : Subtype P, C s.val (⟨t,ht⟩ : Subtype Q).val*(1+M s.val-qext (⟨t,ht⟩ : Subtype Q).val))
        = min (v t) (mu*∑ s : Subtype P, C s.val (⟨t,ht⟩ : Subtype Q).val)
      have hh (s : Subtype P) : C s.val t = C' s ⟨t,ht⟩ := same s ⟨t,ht⟩
      have hqT : qext t = q ⟨t,ht⟩ := qe ⟨t,ht⟩
      simp only [hh,mean,hqT]
      exact hcol ⟨t,ht⟩
    · simp [fun s => outsideT s t ht, min_eq_right (hv t)]

/-- The repaired network may be computed solely on valid compositions. All unsupported
native tuple cells satisfy their equations after extending the coarse voltage by zero. -/
theorem native_of_supported (n k : ℕ) :
    system (fun s : Subtype (@RegisteredCuts.Supported n (k+1)) => RegisteredCuts.mass s.val)
      (fun t : Subtype (@RegisteredCuts.Supported n k) => RegisteredCuts.mass t.val)
      (fun s t => RegisteredCuts.cutEdge s.val t.val) →
    RegisteredCuts.flowSystem n k RegisteredCuts.cutEdge := by
  apply extend _ _ _ _ _ (fun _ _ h => ⟨h.2.1,h.1⟩)
  intro t
  exact Nat.cast_nonneg _

end ElectricalFlow.SupportExtension
