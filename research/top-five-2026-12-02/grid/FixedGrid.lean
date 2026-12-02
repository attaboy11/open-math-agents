import Mathlib

namespace FixedGrid

/-- Signed twice-area for the ordered triple of labels. -/
def det {K : Type*} [Ring K] (x y : Fin 6 → K) (i j k : Fin 6) : K :=
  (x j - x i) * (y k - y i) - (x k - x i) * (y j - y i)

def grid (a d : ℝ) (i : Fin 6) : ℝ := a + d * i.val

theorem cancellation (a d : ℝ) (y : Fin 6 → ℝ) :
    -det (grid a d) y 0 1 2 + det (grid a d) y 0 3 4 -
      det (grid a d) y 1 3 5 + det (grid a d) y 2 4 5 = 0 := by
  norm_num [det, grid, Fin.val_natCast]
  ring

/-- A signature filter for six equally spaced, labeled horizontal coordinates. -/
theorem no_equal_grid (a d : ℝ) (y : Fin 6 → ℝ) :
    ¬ (det (grid a d) y 0 1 2 < 0 ∧ 0 < det (grid a d) y 0 3 4 ∧
       det (grid a d) y 1 3 5 < 0 ∧ 0 < det (grid a d) y 2 4 5) := by
  rintro ⟨h₁,h₂,h₃,h₄⟩
  linarith [cancellation a d y]

def exampleX : Fin 6 → ℤ := ![0, 1, 5, 6, 7, 8]
def exampleY : Fin 6 → ℤ := ![0, 1, 2, -1, -1, -2]

theorem unequal_grid_example :
    (∀ i j : Fin 6, i < j → exampleX i < exampleX j) ∧
    (∀ i j k : Fin 6, i < j → j < k → det exampleX exampleY i j k ≠ 0) ∧
    det exampleX exampleY 0 1 2 = -3 ∧ det exampleX exampleY 0 3 4 = 1 ∧
    det exampleX exampleY 1 3 5 = -1 ∧ det exampleX exampleY 2 4 5 = 1 := by
  decide

end FixedGrid

#print axioms FixedGrid.no_equal_grid
#print axioms FixedGrid.unequal_grid_example
