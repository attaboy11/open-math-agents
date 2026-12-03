import Mathlib

namespace OrderedChart

abbrev HPoint := Fin 3 → ℝ
abbrev APoint := ℝ × ℝ

/-- Determinant of three homogeneous vectors, supplied as rows. -/
def bracket (v w z : HPoint) : ℝ :=
  v 0 * (w 1 * z 2 - w 2 * z 1) - v 1 * (w 0 * z 2 - w 2 * z 0) +
    v 2 * (w 0 * z 1 - w 1 * z 0)

def ideal : HPoint := ![0, 0, 1]
def leftEnd : HPoint := ![1, 0, 0]
def rightEnd : HPoint := ![0, 1, 0]

def weight (v : HPoint) : ℝ := v 0 + v 1

/-- In endpoint coordinates (a,b,c), use the affine chart (b,c)/(a+b). -/
noncomputable def chart (v : HPoint) : APoint := (v 1 / weight v, v 2 / weight v)

def area (p q r : APoint) : ℝ :=
  (q.1 - p.1) * (r.2 - p.2) - (r.1 - p.1) * (q.2 - p.2)

theorem endpoints (v : HPoint) :
    bracket leftEnd v ideal = v 1 ∧ bracket v rightEnd ideal = v 0 := by
  simp [bracket, leftEnd, rightEnd, ideal]

theorem weight_from_endpoints (V : Fin 8 → HPoint)
    (first : V 0 = leftEnd) (last : V 7 = rightEnd)
    (ordered : ∀ i j, i < j → 0 < bracket (V i) (V j) ideal) :
    ∀ i, 0 < weight (V i) := by
  intro i
  by_cases h0 : i = 0
  · simp [h0, first, weight, leftEnd]
  by_cases h7 : i = 7
  · simp [h7, last, weight, rightEnd]
  have hL := ordered 0 i (by omega)
  have hR := ordered i 7 (by omega)
  rw [first, (endpoints (V i)).1] at hL
  rw [last, (endpoints (V i)).2] at hR
  exact add_pos hR hL

theorem horizontal_difference (v w : HPoint)
    (hv : weight v ≠ 0) (hw : weight w ≠ 0) :
    ((chart w).1 - (chart v).1) * (weight v * weight w) = bracket v w ideal := by
  change (w 1 / weight w - v 1 / weight v) * (weight v * weight w) = _
  simp [bracket, ideal]
  field_simp [hv, hw]
  unfold weight
  ring

theorem horizontal_lt_iff (v w : HPoint)
    (hv : 0 < weight v) (hw : 0 < weight w) :
    (chart v).1 < (chart w).1 ↔ 0 < bracket v w ideal := by
  rw [← horizontal_difference v w hv.ne' hw.ne', mul_pos_iff_of_pos_right (mul_pos hv hw), sub_pos]

theorem chart_bracket (v w z : HPoint)
    (hv : weight v ≠ 0) (hw : weight w ≠ 0) (hz : weight z ≠ 0) :
    area (chart v) (chart w) (chart z) * (weight v * weight w * weight z) =
      bracket v w z := by
  unfold area chart
  dsimp
  field_simp [hv, hw, hz]
  unfold weight bracket
  ring

theorem chart_positive_iff (v w z : HPoint)
    (hv : 0 < weight v) (hw : 0 < weight w) (hz : 0 < weight z) :
    0 < area (chart v) (chart w) (chart z) ↔ 0 < bracket v w z := by
  rw [← chart_bracket v w z hv.ne' hw.ne' hz.ne',
      mul_pos_iff_of_pos_right (mul_pos (mul_pos hv hw) hz)]

theorem normalized_eight (V : Fin 8 → HPoint)
    (first : V 0 = leftEnd) (last : V 7 = rightEnd)
    (ordered : ∀ i j, i < j → 0 < bracket (V i) (V j) ideal) :
    (∀ i, 0 < weight (V i)) ∧ StrictMono (fun i => (chart (V i)).1) ∧
    ∀ i j k, area (chart (V i)) (chart (V j)) (chart (V k)) *
      (weight (V i) * weight (V j) * weight (V k)) = bracket (V i) (V j) (V k) := by
  have h := weight_from_endpoints V first last ordered
  exact ⟨h, fun i j hij => (horizontal_lt_iff _ _ (h i) (h j)).mpr (ordered i j hij),
        fun i j k => chart_bracket _ _ _ (h i).ne' (h j).ne' (h k).ne'⟩

/-- Coordinates in the basis (p,q,u), multiplied by its determinant. -/
def cramer (p q u v : HPoint) : HPoint :=
  ![bracket v q u, bracket p v u, bracket p q v]

theorem cramer_pair (p q u v w : HPoint) :
    bracket (cramer p q u v) (cramer p q u w) ideal =
      bracket p q u * bracket v w u := by
  simp [bracket, cramer, ideal]
  ring

theorem cramer_triple (p q u v w z : HPoint) :
    bracket (cramer p q u v) (cramer p q u w) (cramer p q u z) =
      (bracket p q u)^2 * bracket v w z := by
  simp [bracket, cramer]
  ring

/-- A homogeneous realization with a high ninth vector yields an eight-point
affine realization in the prescribed horizontal order, preserving all triple signs. -/
theorem homogeneous_to_affine (V : Fin 8 → HPoint) (u : HPoint)
    (ordered : ∀ i j, i < j → 0 < bracket (V i) (V j) u) :
    ∃ f : Fin 8 → APoint, StrictMono (fun i => (f i).1) ∧
      ∀ i j k, (0 < area (f i) (f j) (f k) ↔ 0 < bracket (V i) (V j) (V k)) ∧
               (area (f i) (f j) (f k) < 0 ↔ bracket (V i) (V j) (V k) < 0) := by
  let C := cramer (V 0) (V 7) u
  have base := ordered 0 7 (by decide)
  have self (v : HPoint) : bracket v v u = 0 := by unfold bracket; ring
  have hc (i : Fin 8) : 0 < weight (C (V i)) := by
    change 0 < bracket (V i) (V 7) u + bracket (V 0) (V i) u
    by_cases h0 : i = 0
    · simpa [h0, self] using base
    by_cases h7 : i = 7
    · simpa [h7, self] using base
    exact add_pos (ordered i 7 (by omega)) (ordered 0 i (by omega))
  refine ⟨fun i => chart (C (V i)), ?_, ?_⟩
  · intro i j hij
    apply (horizontal_lt_iff _ _ (hc i) (hc j)).mpr
    exact (cramer_pair _ _ _ _ _).symm ▸ mul_pos base (ordered i j hij)
  · intro i j k
    have H := chart_bracket (C (V i)) (C (V j)) (C (V k)) (hc i).ne' (hc j).ne' (hc k).ne'
    change _ = bracket (cramer _ _ _ _) (cramer _ _ _ _) (cramer _ _ _ _) at H
    rw [cramer_triple] at H
    have prod := mul_pos (mul_pos (hc i) (hc j)) (hc k)
    have hp : 0 < bracket (V 0) (V 7) u ^ 2 := sq_pos_of_pos base
    constructor
    · rw [← mul_pos_iff_of_pos_right prod, H, mul_pos_iff_of_pos_left hp]
    · constructor
      · intro hn
        apply lt_of_not_ge
        intro hb
        have hlt := mul_neg_of_neg_of_pos hn prod
        rw [H] at hlt
        exact (not_lt_of_ge (mul_nonneg hp.le hb)) hlt
      · intro hn
        apply lt_of_not_ge
        intro ha
        have hlt := mul_neg_of_pos_of_neg hp hn
        rw [← H] at hlt
        exact (not_lt_of_ge (mul_nonneg ha prod.le)) hlt

end OrderedChart

#print axioms OrderedChart.weight_from_endpoints
#print axioms OrderedChart.chart_bracket
#print axioms OrderedChart.normalized_eight
#print axioms OrderedChart.horizontal_lt_iff
#print axioms OrderedChart.homogeneous_to_affine
