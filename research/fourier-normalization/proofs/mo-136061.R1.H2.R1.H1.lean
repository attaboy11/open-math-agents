import OMAReductions.R_mo_136061_R1_H2_R1
import Mathlib.Tactic

/-! Fourier coefficient normalization for the constant-width extremal problem.
The reduction is due to Midvoy. Credit: @attaboy11 for the proof below. -/


private noncomputable def p (j : ℕ) : ℝ := 1 - (j : ℝ)^2
private noncomputable def term (a b : ℕ → ℝ) (t : ℝ) (j : ℕ) : ℝ :=
  a j * Real.cos ((j : ℝ)*t) + b j * Real.sin ((j : ℝ)*t)
private noncomputable def scale (h : ℝ) (a : ℕ → ℝ) (j : ℕ) : ℝ :=
  if j = 0 then 0 else p j * a j / h
private noncomputable def unscale (h c : ℝ) (a : ℕ → ℝ) (j : ℕ) : ℝ :=
  if j = 0 then c else h * a j / p j

private lemma p_ne {j : ℕ} (h : 1 < j) : p j ≠ 0 := by
  have hj : (1 : ℝ) < j := by exact_mod_cast h
  unfold p
  nlinarith [sq_nonneg ((j : ℝ) - 1)]

private noncomputable def F (N : ℕ) (u v : ℕ → ℝ) (t : ℝ) := ∑ j ∈ Finset.range (N+1), term u v t j
private noncomputable def W (N : ℕ) (a b : ℕ → ℝ) (t : ℝ) :=
  ∑ j ∈ Finset.range (N+1), p j * term a b t j
private noncomputable def E (N : ℕ) (a b : ℕ → ℝ) :=
  ∑ j ∈ Finset.range (N+1), ((j : ℝ)^2-1)*(a j^2+b j^2)
private noncomputable def S (N : ℕ) (u v : ℕ → ℝ) :=
  ∑ j ∈ Finset.range (N+1), (8/((j : ℝ)^2-1))*(u j^2+v j^2)

private lemma anti (N : ℕ) (u v : ℕ → ℝ) (z : ∀ j ≤ N, Even j → u j = 0 ∧ v j = 0) (t : ℝ) :
    F N u v (t + Real.pi) = -F N u v t := by
  unfold F
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  rcases Nat.even_or_odd j with he|ho
  · obtain ⟨hu,hv⟩ := z j (by simpa using hj) he
    simp [term, hu, hv]
  · simp [term, mul_add, Real.cos_add, Real.sin_add, Real.sin_nat_mul_pi,
      Real.cos_nat_mul_pi, ho.neg_one_pow, add_comm]

private lemma scale_sum (N : ℕ) (h : ℝ) (hh : 0 < h) (a b : ℕ → ℝ)
    (ha : a 0 = h) :
    ∀ t, W N a b t = h + h * F N (scale h a) (scale h b) t := by
  intro t
  unfold W F
  rw [Finset.mul_sum]
  have zero : ∑ j ∈ Finset.range (N+1), (if j = 0 then h else 0) = h := by simp

  calc
    _ = ∑ j ∈ Finset.range (N+1), ((if j = 0 then h else 0) +
        h * term (scale h a) (scale h b) t j) := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j = 0
      · subst j; simp [term, p, scale, ha]
      · simp [term, scale, hj]; field_simp [hh.ne']
    _ = _ := by rw [Finset.sum_add_distrib, zero]

private lemma scale_energy (N : ℕ) (h : ℝ) (hh : 0 < h) (a b : ℕ → ℝ)
    (ha : a 0 = h) (hb : b 0 = 0) :
    E N a b = -(h^2) + h^2/8 * S N (scale h a) (scale h b) := by
  unfold E S
  rw [Finset.mul_sum]
  have zero : ∑ j ∈ Finset.range (N+1), (if j = 0 then -(h^2) else 0) = -(h^2) := by simp
  calc
    _ = ∑ j ∈ Finset.range (N+1), ((if j = 0 then -(h^2) else 0) +
        h^2/8 * ((8/((j : ℝ)^2-1))*((scale h a j)^2+(scale h b j)^2))) := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hz : j = 0
      · subst j; simp [scale, ha, hb]
      by_cases ho : j = 1
      · subst j; norm_num [scale, p]
      have hp : (j:ℝ)^2-1 ≠ 0 := by
        have := p_ne (j := j) (by omega); unfold p at this; exact sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp this))
      simp only [scale, if_neg hz, zero_add, p]
      field_simp [hh.ne', hp]
      ring
    _ = _ := by rw [Finset.sum_add_distrib, zero]

private lemma retr_inv (h c : ℝ) (hh : 0 < h) (u : ℕ → ℝ) (hu : u 0 = 0) (h1 : u 1 = 0) :
    scale h (unscale h c u) = u := by
  funext j
  by_cases hz : j = 0
  · subst j; simp [scale, hu]
  by_cases ho : j = 1
  · subst j; simp [unscale, scale, p, h1]
  simp only [scale, unscale, if_neg hz]
  field_simp [hh.ne', p_ne (show 1 < j by omega)]

theorem OMA.solution : OMA.R_mo_136061_R1_H2_R1.H1 := by
  intro w N
  dsimp only
  intro hw a b hab hmax
  let h := w/2
  have hh : 0 < h := half_pos hw
  obtain ⟨ha,hb,ha1,hb1,he,hpos⟩ := hab
  change ∀ t, 0 ≤ W N a b t at hpos
  change a 0 = h at ha
  let u := scale h a
  let v := scale h b
  have zu : u 0 = 0 := by simp [u, scale]
  have zv : v 0 = 0 := by simp [v, scale]
  have ou : u 1 = 0 := by simp [u, scale, ha1]
  have ov : v 1 = 0 := by simp [v, scale, hb1]
  have ev : ∀ j ≤ N, 0 < j → Even j → u j = 0 ∧ v j = 0 := by
    intro j hj pos even
    obtain ⟨a0,b0⟩ := he j hj pos even
    simp [u,v,scale, pos.ne', a0,b0]
  have anti' (t : ℝ) : F N u v (t + Real.pi) = - F N u v t := by
    apply anti
    intro j hj even
    rcases Nat.eq_zero_or_pos j with rfl|pos
    · exact ⟨zu,zv⟩
    · exact ev j hj pos even
  refine ⟨u,v,⟨⟨zu,zv,ou,ov,ev⟩,?_⟩,?_,?_⟩
  · intro t
    change |F N u v t| ≤ 1
    have e1 := hpos t
    have e2 := hpos (t + Real.pi)
    rw [scale_sum N h hh a b ha] at e1 e2
    change 0 ≤ h + h * F N u v t at e1
    change 0 ≤ h + h * F N u v (t + Real.pi) at e2
    rw [anti' t] at e2
    have lo : 0 ≤ 1 + F N u v t :=
      nonneg_of_mul_nonneg_right (by nlinarith : 0 ≤ h * (1 + F N u v t)) hh
    have hi : 0 ≤ 1 - F N u v t :=
      nonneg_of_mul_nonneg_right (by nlinarith : 0 ≤ h * (1 - F N u v t)) hh
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro U V H
    obtain ⟨⟨U0,V0,U1,V1,UV⟩,Hball⟩ := H
    let A := unscale h h U
    let B := unscale h 0 V
    have A0 : A 0 = h := by simp [A,unscale]
    have B0 : B 0 = 0 := by simp [B,unscale]
    have au : scale h A = U := retr_inv h h hh U U0 U1
    have bv : scale h B = V := retr_inv h 0 hh V V0 V1
    have cmp := hmax A B
    have maxim : E N A B ≤ E N a b := by
      apply cmp
      refine ⟨A0,B0,?_,?_,?_,?_⟩
      · simp [A,unscale,U1]
      · simp [B,unscale,V1]
      · intro j hj hp even
        obtain ⟨z1,z2⟩ := UV j hj hp even
        simp [A,B,unscale,hp.ne',z1,z2]
      · intro t
        change 0 ≤ W N A B t
        rw [scale_sum N h hh A B A0, au, bv]
        have Ht : |F N U V t| ≤ 1 := Hball t
        have lo := (abs_le.mp Ht).1
        nlinarith [mul_nonneg hh.le (show 0 ≤ 1 + F N U V t by linarith)]
    rw [scale_energy N h hh A B A0 B0, au, bv, scale_energy N h hh a b ha hb] at maxim
    change S N U V ≤ S N (scale h a) (scale h b)
    exact (mul_le_mul_iff_right₀ (show 0 < h^2/8 by positivity)).mp ((add_le_add_iff_left _).mp maxim)
  · rintro ⟨φ,Hφ⟩
    refine ⟨φ,?_⟩
    intro j hj
    by_cases hz : j = 0
    · subst j; simp [hb]
    by_cases ho : j = 1
    · subst j; simp [ha1,hb1]
    have eq := Hφ j hj
    change scale h b j * _ = scale h a j * _ at eq
    simp only [scale, if_neg hz] at eq
    have hp := p_ne (j := j) (by omega)
    field_simp [hh.ne'] at eq
    exact eq

