import Plucker

namespace GapProducts.Ringel

/-- Signed double area on the input points. There are no distinctness or ordering assumptions. -/
def bracket (p : Fin 9 → ℝ × ℝ) (i j k : Fin 9) : ℝ := area (p i) (p j) (p k)

/-- The nine quartic guards selected by the certificate. Each asserts that the
first two signed summands in its particular pivot equation have the same sign. -/
def ProductGuard (p : Fin 9 → ℝ × ℝ) : Prop :=
  0 < ((-(bracket p 0 3 6)) * (bracket p 1 2 3)) * ((bracket p 0 2 3) * (bracket p 1 3 6)) ∧
  0 < ((-(bracket p 0 1 3)) * (bracket p 1 4 7)) * ((-(bracket p 0 1 7)) * (bracket p 1 3 4)) ∧
  0 < ((bracket p 0 1 4) * (bracket p 4 5 8)) * ((-(bracket p 0 4 5)) * (bracket p 1 4 8)) ∧
  0 < ((-(bracket p 0 6 8)) * (bracket p 2 3 6)) * ((-(bracket p 0 2 6)) * (bracket p 3 6 8)) ∧
  0 < ((bracket p 0 4 8) * (bracket p 6 7 8)) * ((bracket p 0 7 8) * (bracket p 4 6 8)) ∧
  0 < ((-(bracket p 1 2 6)) * (bracket p 1 3 7)) * ((bracket p 1 2 7) * (bracket p 1 3 6)) ∧
  0 < ((bracket p 1 4 5) * (bracket p 2 5 8)) * ((-(bracket p 1 5 8)) * (bracket p 2 4 5)) ∧
  0 < ((-(bracket p 1 2 5)) * (bracket p 2 6 8)) * ((-(bracket p 1 2 8)) * (bracket p 2 5 6)) ∧
  0 < ((bracket p 1 6 7) * (bracket p 4 7 8)) * ((-(bracket p 1 7 8)) * (bracket p 4 6 7))

/-- The nine comparisons sum to a strict inequality from a number to itself. -/
theorem impossible_of_productGuard (p : Fin 9 → ℝ × ℝ) (h : ProductGuard p) : False := by
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := h
  have row1 : logPair (bracket p 0 3 6) (bracket p 1 2 3) < logPair (bracket p 0 1 3) (bracket p 2 3 6) := by
    have eqn : ((-(bracket p 0 3 6)) * (bracket p 1 2 3)) + ((bracket p 0 2 3) * (bracket p 1 3 6)) + ((-(bracket p 0 1 3)) * (bracket p 2 3 6)) = 0 := by
      unfold bracket area
      ring
    simpa only [logPair_neg_left] using (logPair_lt_of_product_pos eqn g1).1
  have row2 : logPair (bracket p 0 1 3) (bracket p 1 4 7) < logPair (bracket p 0 1 4) (bracket p 1 3 7) := by
    have eqn : ((-(bracket p 0 1 3)) * (bracket p 1 4 7)) + ((-(bracket p 0 1 7)) * (bracket p 1 3 4)) + ((bracket p 0 1 4) * (bracket p 1 3 7)) = 0 := by
      unfold bracket area
      ring
    simpa only [logPair_neg_left] using (logPair_lt_of_product_pos eqn g2).1
  have row3 : logPair (bracket p 0 1 4) (bracket p 4 5 8) < logPair (bracket p 0 4 8) (bracket p 1 4 5) := by
    have eqn : ((bracket p 0 1 4) * (bracket p 4 5 8)) + ((-(bracket p 0 4 5)) * (bracket p 1 4 8)) + ((bracket p 0 4 8) * (bracket p 1 4 5)) = 0 := by
      unfold bracket area
      ring
    simpa only [logPair_neg_left] using (logPair_lt_of_product_pos eqn g3).1
  have row4 : logPair (bracket p 0 6 8) (bracket p 2 3 6) < logPair (bracket p 0 3 6) (bracket p 2 6 8) := by
    have eqn : ((-(bracket p 0 6 8)) * (bracket p 2 3 6)) + ((-(bracket p 0 2 6)) * (bracket p 3 6 8)) + ((bracket p 0 3 6) * (bracket p 2 6 8)) = 0 := by
      unfold bracket area
      ring
    simpa only [logPair_neg_left] using (logPair_lt_of_product_pos eqn g4).1
  have row5 : logPair (bracket p 0 4 8) (bracket p 6 7 8) < logPair (bracket p 0 6 8) (bracket p 4 7 8) := by
    have eqn : ((bracket p 0 4 8) * (bracket p 6 7 8)) + ((bracket p 0 7 8) * (bracket p 4 6 8)) + ((-(bracket p 0 6 8)) * (bracket p 4 7 8)) = 0 := by
      unfold bracket area
      ring
    simpa only [logPair_neg_left] using (logPair_lt_of_product_pos eqn g5).1
  have row6 : logPair (bracket p 1 2 6) (bracket p 1 3 7) < logPair (bracket p 1 2 3) (bracket p 1 6 7) := by
    have eqn : ((-(bracket p 1 2 6)) * (bracket p 1 3 7)) + ((bracket p 1 2 7) * (bracket p 1 3 6)) + ((bracket p 1 2 3) * (bracket p 1 6 7)) = 0 := by
      unfold bracket area
      ring
    simpa only [logPair_neg_left] using (logPair_lt_of_product_pos eqn g6).1
  have row7 : logPair (bracket p 1 4 5) (bracket p 2 5 8) < logPair (bracket p 1 2 5) (bracket p 4 5 8) := by
    have eqn : ((bracket p 1 4 5) * (bracket p 2 5 8)) + ((-(bracket p 1 5 8)) * (bracket p 2 4 5)) + ((-(bracket p 1 2 5)) * (bracket p 4 5 8)) = 0 := by
      unfold bracket area
      ring
    simpa only [logPair_neg_left] using (logPair_lt_of_product_pos eqn g7).1
  have row8 : logPair (bracket p 1 2 5) (bracket p 2 6 8) < logPair (bracket p 1 2 6) (bracket p 2 5 8) := by
    have eqn : ((-(bracket p 1 2 5)) * (bracket p 2 6 8)) + ((-(bracket p 1 2 8)) * (bracket p 2 5 6)) + ((bracket p 1 2 6) * (bracket p 2 5 8)) = 0 := by
      unfold bracket area
      ring
    simpa only [logPair_neg_left] using (logPair_lt_of_product_pos eqn g8).1
  have row9 : logPair (bracket p 1 6 7) (bracket p 4 7 8) < logPair (bracket p 1 4 7) (bracket p 6 7 8) := by
    have eqn : ((bracket p 1 6 7) * (bracket p 4 7 8)) + ((-(bracket p 1 7 8)) * (bracket p 4 6 7)) + ((-(bracket p 1 4 7)) * (bracket p 6 7 8)) = 0 := by
      unfold bracket area
      ring
    simpa only [logPair_neg_left] using (logPair_lt_of_product_pos eqn g9).1
  unfold logPair at row1 row2 row3 row4 row5 row6 row7 row8 row9
  linarith only [row1, row2, row3, row4, row5, row6, row7, row8, row9]

/-- Negatively oriented triples from the published Ringel table, in sorted order. -/
def negativeTriples : List (Nat × Nat × Nat) :=
  [(1, 2, 3), (1, 2, 4), (1, 2, 5), (1, 2, 6), (1, 2, 8), (1, 5, 6), (1, 5, 8), (1, 7, 8), (2, 7, 8), (3, 5, 6), (3, 5, 8), (3, 7, 8), (4, 5, 6), (4, 5, 7), (4, 5, 8), (4, 6, 7), (4, 6, 8), (4, 7, 8), (5, 7, 8), (6, 7, 8)]

/-- Agreement on all 84 increasing triples, with positive area counterclockwise. -/
def Realizes (p : Fin 9 → ℝ × ℝ) : Prop :=
  ∀ i j k : Fin 9, i < j → j < k →
    if (i.val, j.val, k.val) ∈ negativeTriples then bracket p i j k < 0 else 0 < bracket p i j k

theorem productGuard_of_realizes (p : Fin 9 → ℝ × ℝ) (h : Realizes p) : ProductGuard p := by
  have h013 : 0 < (bracket p 0 1 3) :=
    h 0 1 3 (by decide) (by decide)
  have h014 : 0 < (bracket p 0 1 4) :=
    h 0 1 4 (by decide) (by decide)
  have h017 : 0 < (bracket p 0 1 7) :=
    h 0 1 7 (by decide) (by decide)
  have h023 : 0 < (bracket p 0 2 3) :=
    h 0 2 3 (by decide) (by decide)
  have h026 : 0 < (bracket p 0 2 6) :=
    h 0 2 6 (by decide) (by decide)
  have h036 : 0 < (bracket p 0 3 6) :=
    h 0 3 6 (by decide) (by decide)
  have h045 : 0 < (bracket p 0 4 5) :=
    h 0 4 5 (by decide) (by decide)
  have h048 : 0 < (bracket p 0 4 8) :=
    h 0 4 8 (by decide) (by decide)
  have h068 : 0 < (bracket p 0 6 8) :=
    h 0 6 8 (by decide) (by decide)
  have h078 : 0 < (bracket p 0 7 8) :=
    h 0 7 8 (by decide) (by decide)
  have h123 : (bracket p 1 2 3) < 0 :=
    h 1 2 3 (by decide) (by decide)
  have h125 : (bracket p 1 2 5) < 0 :=
    h 1 2 5 (by decide) (by decide)
  have h126 : (bracket p 1 2 6) < 0 :=
    h 1 2 6 (by decide) (by decide)
  have h127 : 0 < (bracket p 1 2 7) :=
    h 1 2 7 (by decide) (by decide)
  have h128 : (bracket p 1 2 8) < 0 :=
    h 1 2 8 (by decide) (by decide)
  have h134 : 0 < (bracket p 1 3 4) :=
    h 1 3 4 (by decide) (by decide)
  have h136 : 0 < (bracket p 1 3 6) :=
    h 1 3 6 (by decide) (by decide)
  have h137 : 0 < (bracket p 1 3 7) :=
    h 1 3 7 (by decide) (by decide)
  have h145 : 0 < (bracket p 1 4 5) :=
    h 1 4 5 (by decide) (by decide)
  have h147 : 0 < (bracket p 1 4 7) :=
    h 1 4 7 (by decide) (by decide)
  have h148 : 0 < (bracket p 1 4 8) :=
    h 1 4 8 (by decide) (by decide)
  have h158 : (bracket p 1 5 8) < 0 :=
    h 1 5 8 (by decide) (by decide)
  have h167 : 0 < (bracket p 1 6 7) :=
    h 1 6 7 (by decide) (by decide)
  have h178 : (bracket p 1 7 8) < 0 :=
    h 1 7 8 (by decide) (by decide)
  have h236 : 0 < (bracket p 2 3 6) :=
    h 2 3 6 (by decide) (by decide)
  have h245 : 0 < (bracket p 2 4 5) :=
    h 2 4 5 (by decide) (by decide)
  have h256 : 0 < (bracket p 2 5 6) :=
    h 2 5 6 (by decide) (by decide)
  have h258 : 0 < (bracket p 2 5 8) :=
    h 2 5 8 (by decide) (by decide)
  have h268 : 0 < (bracket p 2 6 8) :=
    h 2 6 8 (by decide) (by decide)
  have h368 : 0 < (bracket p 3 6 8) :=
    h 3 6 8 (by decide) (by decide)
  have h458 : (bracket p 4 5 8) < 0 :=
    h 4 5 8 (by decide) (by decide)
  have h467 : (bracket p 4 6 7) < 0 :=
    h 4 6 7 (by decide) (by decide)
  have h468 : (bracket p 4 6 8) < 0 :=
    h 4 6 8 (by decide) (by decide)
  have h478 : (bracket p 4 7 8) < 0 :=
    h 4 7 8 (by decide) (by decide)
  have h678 : (bracket p 6 7 8) < 0 :=
    h 6 7 8 (by decide) (by decide)
  exact ⟨(mul_pos (mul_pos_of_neg_of_neg (neg_neg_of_pos h036) h123) (mul_pos h023 h136)),
    (mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (neg_neg_of_pos h013) h147) (mul_neg_of_neg_of_pos (neg_neg_of_pos h017) h134)),
    (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg h014 h458) (mul_neg_of_neg_of_pos (neg_neg_of_pos h045) h148)),
    (mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (neg_neg_of_pos h068) h236) (mul_neg_of_neg_of_pos (neg_neg_of_pos h026) h368)),
    (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg h048 h678) (mul_neg_of_pos_of_neg h078 h468)),
    (mul_pos (mul_pos (neg_pos.mpr h126) h137) (mul_pos h127 h136)),
    (mul_pos (mul_pos h145 h258) (mul_pos (neg_pos.mpr h158) h245)),
    (mul_pos (mul_pos (neg_pos.mpr h125) h268) (mul_pos (neg_pos.mpr h128) h256)),
    (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg h167 h478) (mul_neg_of_pos_of_neg (neg_pos.mpr h178) h467))⟩

/-- The full 84-sign table cannot be realized by nine real affine planar points. -/
theorem not_realizable (p : Fin 9 → ℝ × ℝ) : ¬ Realizes p :=
  fun h => impossible_of_productGuard p (productGuard_of_realizes p h)

end GapProducts.Ringel
