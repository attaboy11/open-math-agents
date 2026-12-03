import CutCurrent

namespace ElectricalFlow
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

def div (w : V → V → ℚ) (f : V → ℚ) (i : V) := ∑ j, w i j * (f i - f j)

omit [DecidableEq V] in
theorem sum_div (w : V → V → ℚ) (hs : ∀ i j, w i j = w j i) (f : V → ℚ) :
    ∑ i, div w f i = 0 := by
  unfold div
  have h : (∑ i, ∑ j, w i j * (f i - f j)) = -(∑ i, ∑ j, w i j * (f i - f j)) := by
    calc
      _ = ∑ i, ∑ j, -(w j i * (f j - f i)) := by
        apply sum_congr rfl
        intro i _
        apply sum_congr rfl
        intro j _
        rw [hs i j];ring
      _ = -(∑ i, ∑ j, w j i * (f j - f i)) := by simp [sum_neg_distrib]
      _ = _ := by rw [sum_comm]
  linarith

/-- Adding the potential at a fixed reference vertex in every output removes
the constant kernel of the Laplacian on a connected network. -/
def grounded (w : V → V → ℚ) (ref : V) : (V → ℚ) →ₗ[ℚ] (V → ℚ) where
  toFun f := fun i => div w f i + f ref
  map_add' f g := by
    ext i
    change (∑ j, w i j * ((f i + g i) - (f j + g j))) + _ = _
    simp only [Pi.add_apply, div]
    simp_rw [show ∀ a b c d : ℚ, (a+b)-(c+d)=(a-c)+(b-d) by intros;ring,
      mul_add, sum_add_distrib]
    ring
  map_smul' c f := by
    ext i
    change (∑ j, w i j * (c*f i - c*f j)) + c * f ref = c * ((∑ j, w i j * (f i-f j)) + f ref)
    simp_rw [← mul_sub, mul_left_comm (w i _) c, ← mul_sum]
    ring

theorem potential_exists (w : V → V → ℚ) (hn : ∀ i j, 0 ≤ w i j)
    (hs : ∀ i j, w i j = w j i) (ref : V)
    (conn : ∀ v, Relation.ReflTransGen (fun i j => 0 < w i j) ref v)
    (b : V → ℚ) (hb : ∑ i, b i = 0) : ∃ f : V → ℚ, ∀ i, div w f i = b i := by
  let T := grounded w ref
  have sumT (f : V → ℚ) (b' : V → ℚ) (hh : T f = b') (hz : ∑ i, b' i = 0) : f ref = 0 := by
    have he (i : V) : div w f i + f ref = b' i := congrFun hh i
    have e : ∑ i, (div w f i + f ref) = 0 := by simp_rw [he]; exact hz
    rw [sum_add_distrib, sum_div w hs f, zero_add] at e
    have : Nonempty V := ⟨ref⟩
    simpa [Finset.sum_const, nsmul_eq_mul, Nat.cast_ne_zero.mpr Fintype.card_pos.ne'] using e
  have inject : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f h
    have h0 := sumT f 0 h (by simp)
    have hf (i : V) : div w f i = 0 := by
      have hh : div w f i + f ref = 0 := congrFun h i
      simpa [h0] using hh
    have supply : ∑ i, max 0 (∑ j, w i j * (f i - f j)) = 0 := by
      change ∑ i, max 0 (div w f i) = 0
      simp [hf]
    have edge (i j : V) (hij : 0 < w i j) : f i = f j := by
      have h1 := edge_current_le_supply w hn hs f i j
      have h2 := edge_current_le_supply w hn hs f j i
      rw [supply] at h1 h2
      rw [hs j i] at h2
      nlinarith
    funext i
    have H : f ref = f i := by
      induction conn i with
      | refl => rfl
      | tail _ h eq => exact eq.trans (edge _ _ h)
    exact H.symm.trans h0
  obtain ⟨f,hf⟩ := (LinearMap.injective_iff_surjective.mp inject) b
  have h0 := sumT f b hf hb
  exact ⟨f, fun i => by
    have h : div w f i + f ref = b i := congrFun hf i
    simpa [h0] using h⟩

/-- Error bound for a candidate potential. The integer computation supplies an upper bound
for the right-hand side and a lower bound for the conductance of every incidence. -/
theorem verified_voltage (w : V → V → ℚ) (hn : ∀ i j, 0 ≤ w i j)
    (hs : ∀ i j, w i j = w j i) (ref : V)
    (conn : ∀ v, Relation.ReflTransGen (fun i j => 0 < w i j) ref v)
    (b : V → ℚ) (hb : ∑ i, b i = 0) (p : V → ℚ) :
    ∃ f : V → ℚ, (∀ i, div w f i = b i) ∧ ∀ i j,
      w i j * |(p i - p j) - (f i - f j)| ≤ ∑ t, max 0 (div w p t - b t) := by
  obtain ⟨f,hf⟩ := potential_exists w hn hs ref conn b hb
  let g := fun i => p i - f i
  have hg (i : V) : (∑ j, w i j * (g i - g j)) = div w p i - b i := by
    rw [← hf i]
    unfold div g
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    ring
  refine ⟨f,hf,?_⟩
  intro i j
  have h1 := edge_current_le_supply w hn hs g i j
  have h2 := edge_current_le_supply w hn hs g j i
  simp_rw [hg] at h1 h2
  rw [hs j i] at h2
  let d := (p i - p j) - (f i - f j)
  have A : w i j * (g i - g j) = w i j * d := by unfold g d; ring
  have B : w i j * (g j - g i) = -(w i j * d) := by unfold g d; ring
  rw [A] at h1
  rw [B] at h2
  change w i j * |d| ≤ _
  rw [← abs_of_nonneg (hn i j), ← abs_mul]
  exact abs_le.mpr ⟨by linarith only [h2], h1⟩

end ElectricalFlow
#print axioms ElectricalFlow.potential_exists
#print axioms ElectricalFlow.verified_voltage
