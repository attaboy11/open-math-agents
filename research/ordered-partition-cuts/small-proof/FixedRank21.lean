import Network21

set_option maxRecDepth 12000
namespace Ordered21
open RegisteredCuts ElectricalFlow ElectricalFlow.SupportExtension ElectricalFlow.Bipartite
open Finset CutIncidence.MaskCode ElectricalFlow.ExactCertificate
open scoped Classical

theorem discrepancy_eq (t : Coarse) :
    load c trial t - demand t = discrepancy (rows t) a b D R (q t) (v t) U M := by
  unfold load discrepancy demand
  rw [coeff_cols]
  unfold mu
  apply congrArg₂ (· - ·)
  · simp only [c,ite_mul,zero_mul,← Finset.sum_filter,trial,Sum.elim_inl,Sum.elim_inr]
    change (∑ s∈rows t, ((v t:ℚ)*a s/R)*(1+((b s:ℚ)/((D:ℚ)*R)-(q t:ℚ)/D))) = _
    apply sum_congr rfl
    intro s _
    have hd : (D:ℚ) ≠ 0 := by exact_mod_cast dpos.ne'
    have hr : (R:ℚ) ≠ 0 := by exact_mod_cast rpos.ne'
    field_simp
  · rfl

private theorem clear_cap (v y L U M : ℕ) (hl : L≠0) (hm : M≠0) :
    ((L:ℚ)*M)*min (v:ℚ) ((U:ℚ)/M*((v:ℚ)*y/L)) =
      ((v*min (M*L) (U*y) : ℕ):ℚ) := by
  push_cast
  rw [mul_min_of_nonneg _ _ (by positivity),mul_min_of_nonneg _ _ (by positivity)]
  have hl' : (L:ℚ) ≠ 0 := by exact_mod_cast hl
  have hm' : (M:ℚ) ≠ 0 := by exact_mod_cast hm
  congr 1 <;> field_simp

theorem scaled_cap (h : checkedCols) (t : Coarse) :
    ((R:ℚ)*M)*demand t = (Check21.checkedCap (enc t.val)-1 : ℕ) := by
  change (R:ℚ)*M*min (v t:ℚ) (mu * ∑ s, c s t) = _
  rw [coeff_cols,(column_result t (h t)).2.2.1]
  have H := clear_cap (v t) (∑ s∈rows t,a s) R U M rpos.ne' mpos.ne'
  push_cast only [Nat.cast_sum] at H
  exact H

theorem budget_one (hc : checkedCols) (t : Coarse) :
    max 0 (load c trial t - demand t) ≤ (1:ℚ)/116280000 := by
  have hco := column_result t (hc t)
  have hq : q t ≤ D := by have h := hco.1; change 5*q t<D at h; omega
  have eqdis := scaled_positive_residual (rows t) a b D R (q t) (v t) U M
    dpos rpos hq mpos
  change (D:ℚ)*R^2*M*max 0 (discrepancy (rows t) a b D R (q t) (v t) U M) =
    ((columnNumerator (rows t) a b D R (q t) (v t) U M : ℕ):ℚ) at eqdis
  rw [← discrepancy_eq t] at eqdis
  have ineq : ((columnNumerator (rows t) a b D R (q t) (v t) U M : ℕ):ℚ) * 116280000
      < (D:ℚ)*R^2*M := by
    exact_mod_cast hco.2.2.2
  rw [← eqdis, mul_assoc] at ineq
  have hK : 0<(D:ℚ)*R^2*M := mul_pos (mul_pos (Nat.cast_pos.mpr dpos) (pow_pos (Nat.cast_pos.mpr rpos) _)) (Nat.cast_pos.mpr mpos)
  apply (le_div_iff₀ (by norm_num : (0:ℚ)<116280000)).2
  apply le_of_lt
  apply (mul_lt_mul_iff_right₀ hK).mp
  simpa only [mul_one] using ineq

theorem total_budget (hc : checkedCols) :
    (∑ t, max 0 (load c trial t - demand t)) ≤ (1:ℚ)/3000 := by
  calc
    _ ≤ ∑ _ : Coarse, (1:ℚ)/116280000 := Finset.sum_le_sum (fun t _ => budget_one hc t)
    _ = _ := by
      rw [sum_const,card_univ]
      have hh : Fintype.card Coarse = 38760 := by
        rw [Fintype.card_coe, card_powersetCard, card_range]
        decide +kernel
      rw [hh]
      norm_num

def ref : Coarse := ⟨range 14,mem_powersetCard.mpr ⟨range_mono (by decide),card_range _⟩⟩

theorem connected (hr : checkedRows) (u : Fine ⊕ Coarse) :
    Relation.ReflTransGen (fun i j => 0 < weight c i j) (.inr ref) u := by
  have H := MaskConnected.from_coarse ref u
  refine Relation.ReflTransGen.mono (r := @MaskConnected.step ℕ _ (range 20) 14) (p := fun i j => 0 < weight c i j) ?_ _ _ H
  intro i j hi
  cases i with
  | inl s => cases j with
    | inl s' => exact False.elim hi
    | inr t => exact lt_of_lt_of_le (by norm_num : (0:ℚ)<3/2) (coeff_lower hr s t hi)
  | inr t => cases j with
    | inr t' => exact False.elim hi
    | inl s => exact lt_of_lt_of_le (by norm_num : (0:ℚ)<3/2) (coeff_lower hr s t hi)

private theorem transfer_mass {A B : Type*} [Fintype A] [Fintype B] (g : A → ℕ) (f : B → ℕ)
    (d : A → ℚ) (r m : ℕ) (hr : r ≠ 0) (hm : m ≠ 0)
    (hdata : (∑ t, g t) = m*r*(∑ s, f s))
    (hpoint : ∀ t, ((r:ℚ)*m)*d t = (g t:ℚ)) :
    (∑ t,d t)=(∑ s,(f s:ℚ)) := by
  have hR : (r:ℚ) ≠ 0 := by exact_mod_cast hr
  have hM : (m:ℚ) ≠ 0 := by exact_mod_cast hm
  apply mul_left_cancel₀ (mul_ne_zero hR hM)
  rw [mul_sum]
  simp_rw [hpoint]
  have H := congrArg (fun x : ℕ => (x:ℚ)) hdata
  simp only [Nat.cast_sum, Nat.cast_mul] at H
  simpa only [mul_comm (r:ℚ) m] using H

theorem mass_eq (hr : checkedRows) (hc : checkedCols)
    (hm : (∑ t : Coarse, (Check21.checkedCap (enc t.val)-1))=M*R*(∑ s : Fine,w s)) :
    (∑ t,demand t)=(∑ t,∑ s,c s t) := by
  calc
    ∑ t,demand t = ∑ s,(w s:ℚ) :=
      transfer_mass (fun t : Coarse => Check21.checkedCap (enc t.val)-1) w demand
        R M rpos.ne' mpos.ne' hm (scaled_cap hc)
    _ = ∑ t,∑ s,c s t := by rw [sum_comm]; simp_rw [coeff_rows hr]

theorem normalized_small_system (hr : checkedRows) (hc : checkedCols)
    (hm : (∑ t : Coarse, (Check21.checkedCap (enc t.val)-1)) = M*R*(∑ s : Fine,w s)) :
    system (fun s : Fine => (w s:ℚ)) (fun t : Coarse => (v t:ℚ)) maskEdge := by
  apply system_of_column_budget _ _ _ mu mu_ge_one c (coeff_correct hr) coeff_nonneg
    (fun s t e => lt_of_lt_of_le (by norm_num : (0:ℚ)<3/2) (coeff_lower hr s t e))
    (fun s => by exact_mod_cast (fine_pos hr s).ne') (coeff_rows hr) (.inr ref) (connected hr)
    demand (fun _ => rfl) (mass_eq hr hc hm) trial (trial_rows hr) (3/2) (4/5) (1/3000)
    (by norm_num) (by norm_num) (total_budget hc) _ (fun s t _ => trial_lower hc s t)
  intro s t hp
  by_cases e : maskEdge s t
  · exact coeff_lower hr s t e
  · simp [c,e] at hp

theorem fixed_rank_from_totals (hr : checkedRows) (hc : checkedCols)
    (hm : (∑ t : Coarse, (Check21.checkedCap (enc t.val)-1)) = M*R*(∑ s : Fine,w s)) :
    maskSystem 21 15 (by decide) (by decide) := by
  have wf : (maskMass 21 16 (by decide) (by decide)) =
       (fun s : Fine => (844757641728000:ℚ) * (w s:ℚ)) := by
    funext s
    exact normalized_mass21 (by decide) s (ReviewedMask.checkRow_weight (hr s))
  have vt : (maskMass 21 15 (by decide) (by decide)) =
       (fun t : Coarse => (844757641728000:ℚ) * (v t:ℚ)) := by
    funext t
    exact normalized_mass21 (by decide) t (ReviewedMask.checkCol_weight (column_result t (hc t)).2.1)
  unfold maskSystem
  rw [wf,vt]
  exact scale_system _ (by norm_num) _ _ _ (normalized_small_system hr hc hm)

end Ordered21
