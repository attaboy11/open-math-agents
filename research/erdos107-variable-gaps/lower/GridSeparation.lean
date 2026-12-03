import Mathlib

namespace GridSeparation

/-- Twice the signed triangle area, with labels in their left-to-right order. -/
def area {K : Type*} [Ring K] (x y : Fin 6 → K) (i j k : Fin 6) : K :=
  (x j - x i) * (y k - y i) - (x k - x i) * (y j - y i)

/-- This expression depends only on the six horizontal coordinates. -/
def wall {K : Type*} [Ring K] (x : Fin 6 → K) : K :=
  (x 1 - x 0) * (x 4 - x 3) * (x 5 - x 2) -
  (x 2 - x 1) * (x 5 - x 4) * (x 3 - x 0)

/-- An alternating minor identity between five triangle-area forms. -/
theorem cancellation (x y : Fin 6 → ℝ) :
    (x 5 - x 4) * (x 3 - x 1) * (x 3 - x 0) * area x y 0 1 2 -
    (x 1 - x 0) * (x 3 - x 1) * (x 5 - x 2) * area x y 0 3 4 +
    (x 1 - x 0) * (x 4 - x 2) * (x 3 - x 0) * area x y 1 3 5 -
    (x 1 - x 0) * (x 3 - x 1) * (x 3 - x 0) * area x y 2 4 5 +
    wall x * area x y 0 1 3 = 0 := by
  unfold area wall
  ring

def four {K : Type*} [Ring K] [LT K] (x y : Fin 6 → K) : Prop :=
  area x y 0 1 2 < 0 ∧ 0 < area x y 0 3 4 ∧
  area x y 1 3 5 < 0 ∧ 0 < area x y 2 4 5

theorem forced_sign (x y : Fin 6 → ℝ) (hx : StrictMono x) (h : four x y) :
    0 < wall x * area x y 0 1 3 := by
  obtain ⟨ha,hb,hc,hd⟩ := h
  have pos (i j : Fin 6) (hij : i < j) : 0 < x j - x i := sub_pos.mpr (hx hij)
  have h1 := mul_neg_of_pos_of_neg
    (mul_pos (mul_pos (pos 4 5 (by decide)) (pos 1 3 (by decide))) (pos 0 3 (by decide))) ha
  have h2 := mul_pos
    (mul_pos (mul_pos (pos 0 1 (by decide)) (pos 1 3 (by decide))) (pos 2 5 (by decide))) hb
  have h3 := mul_neg_of_pos_of_neg
    (mul_pos (mul_pos (pos 0 1 (by decide)) (pos 2 4 (by decide))) (pos 0 3 (by decide))) hc
  have h4 := mul_pos
    (mul_pos (mul_pos (pos 0 1 (by decide)) (pos 1 3 (by decide))) (pos 0 3 (by decide))) hd
  linarith only [h1,h2,h3,h4,cancellation x y]

theorem no_single_grid (x : Fin 6 → ℝ) (hx : StrictMono x) :
    ¬ ((∃ y, four x y ∧ area x y 0 1 3 < 0) ∧
       (∃ y, four x y ∧ 0 < area x y 0 1 3)) := by
  rintro ⟨⟨y,hy,hn⟩,z,hz,hp⟩
  have negative := neg_of_mul_pos_left (forced_sign x y hx hy) hn.le
  have positive := pos_of_mul_pos_left (forced_sign x z hx hz) hp.le
  exact (not_lt_of_ge positive.le) negative

def generic {K : Type*} [Ring K] (x y : Fin 6 → K) : Prop :=
  ∀ i j k : Fin 6, i < j → j < k → area x y i j k ≠ 0

def negativeX : Fin 6 → ℤ := ![0,1,5,6,7,8]
def negativeY : Fin 6 → ℤ := ![0,1,2,-1,-1,-2]
def positiveX : Fin 6 → ℤ := ![0,1,2,3,7,8]
def positiveY : Fin 6 → ℤ := ![0,-1,-3,0,1,2]

theorem examples :
    (∀ i j : Fin 6, i < j → negativeX i < negativeX j) ∧
    (∀ i j : Fin 6, i < j → positiveX i < positiveX j) ∧
    generic negativeX negativeY ∧ generic positiveX positiveY ∧
    four negativeX negativeY ∧ four positiveX positiveY ∧
    area negativeX negativeY 0 1 3 < 0 ∧ 0 < area positiveX positiveY 0 1 3 := by
  unfold generic four
  decide

end GridSeparation

#print axioms GridSeparation.no_single_grid
#print axioms GridSeparation.examples
