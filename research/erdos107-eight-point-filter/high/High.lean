import Ringel
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fin.Tuple.Basic

namespace GapProducts.High

/-- Height on the nonvertical line through a and b at horizontal coordinate X. -/
noncomputable def lineHeight (a b : ℝ × ℝ) (X : ℝ) : ℝ :=
  a.2 + (b.2 - a.2) * (X - a.1) / (b.1 - a.1)

theorem above_iff {a b : ℝ × ℝ} {X Y : ℝ} (hx : a.1 < b.1) :
    lineHeight a b X < Y ↔ 0 < area a b (X,Y) := by
  unfold lineHeight area
  dsimp
  rw [← lt_sub_iff_add_lt', div_lt_iff₀ (sub_pos.mpr hx)]
  constructor <;> intro h <;> linarith

theorem below_iff {a b : ℝ × ℝ} {X Y : ℝ} (hx : a.1 < b.1) :
    Y < lineHeight a b X ↔ area a b (X,Y) < 0 := by
  unfold lineHeight area
  dsimp
  rw [← sub_lt_iff_lt_add', lt_div_iff₀ (sub_pos.mpr hx)]
  constructor <;> intro h <;> linarith

/-- For any finite family and any chosen abscissa X, all sufficiently high
(or low) ordinates give the same strict turn on every left-to-right pair. -/
theorem height_bounds {ι : Type*} [Finite ι] (p : ι → ℝ × ℝ) (X : ℝ) :
    ∃ high low : ℝ,
      (∀ Y > high, ∀ i j, (p i).1 < (p j).1 → 0 < area (p i) (p j) (X,Y)) ∧
      (∀ Y < low, ∀ i j, (p i).1 < (p j).1 → area (p i) (p j) (X,Y) < 0) := by
  let heights : ι × ι → ℝ := fun q => lineHeight (p q.1) (p q.2) X
  obtain ⟨high,hh⟩ := Finite.exists_le heights
  obtain ⟨low,hl⟩ := Finite.exists_ge heights
  exact ⟨high,low,fun _ h i j hij => (above_iff hij).mp ((hh (i,j)).trans_lt h),
    fun _ h i j hij => (below_iff hij).mp (h.trans_le (hl (i,j)))⟩

/-- Append either common sign; the new point has strictly greater x than all
old points. The case of an empty finite family is also allowed. -/
theorem right_extension {n : Nat} (p : Fin n → ℝ × ℝ)
    (hx : StrictMono (fun i => (p i).1)) (positive : Bool) :
    ∃ q : ℝ × ℝ, (∀ i, (p i).1 < q.1) ∧
      ∀ i j : Fin n, i < j →
        if positive then 0 < area (p i) (p j) q else area (p i) (p j) q < 0 := by
  obtain ⟨X,hX⟩ := Finite.exists_le (fun i => (p i).1)
  obtain ⟨H,L,hg,hl⟩ := height_bounds p (X+1)
  cases positive with
  | false =>
      exact ⟨(X+1,L-1),fun i => (hX i).trans_lt (by linarith),
        fun i j h => hl (L-1) (by linarith) i j (hx h)⟩
  | true =>
      exact ⟨(X+1,H+1),fun i => (hX i).trans_lt (by linarith),
        fun i j h => hg (H+1) (by linarith) i j (hx h)⟩

/-- A realization of the eight-element restriction in the original Ringel labeling 1,...,8. -/
def RingelTail (p : Fin 8 → ℝ × ℝ) : Prop :=
  ∀ i j k : Fin 8, i < j → j < k →
    if (i.succ.val,j.succ.val,k.succ.val) ∈ Ringel.negativeTriples
      then area (p i) (p j) (p k) < 0 else 0 < area (p i) (p j) (p k)

theorem area_cycle (a b c : ℝ × ℝ) : area a b c = area b c a := by
  unfold area
  ring

/-- The particular eight-element restriction cannot have these eight labels
in strictly increasing x order. The fresh high point is assigned Ringel label 0. -/
theorem not_ringel_tail_in_order (p : Fin 8 → ℝ × ℝ)
    (hx : StrictMono (fun i => (p i).1)) : ¬ RingelTail p := by
  intro h
  obtain ⟨q,_,hq⟩ := right_extension p hx true
  apply Ringel.not_realizable (Fin.cons q p)
  intro i j k hij hjk
  cases k using Fin.cases with
  | zero => exact False.elim (Fin.not_lt_zero j hjk)
  | succ k =>
    cases j using Fin.cases with
    | zero => exact False.elim (Fin.not_lt_zero i hij)
    | succ j =>
      cases i using Fin.cases with
      | zero =>
        have hn : (0,j.succ.val,k.succ.val) ∉ Ringel.negativeTriples := by
          simp [Ringel.negativeTriples]
        simp only [Fin.val_zero, hn, if_false, Ringel.bracket, Fin.cons_zero, Fin.cons_succ]
        rw [area_cycle]
        exact hq j k (Fin.succ_lt_succ_iff.mp hjk)
      | succ i =>
        simpa only [Ringel.bracket, Fin.cons_succ] using h i j k
          (Fin.succ_lt_succ_iff.mp hij) (Fin.succ_lt_succ_iff.mp hjk)

end GapProducts.High
