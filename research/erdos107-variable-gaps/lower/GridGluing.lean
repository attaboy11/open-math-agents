import GridSeparation

namespace GridGluing

/-- Two equally spaced first/last horizontal triples permit an affine match.
Both templates' second difference in height is -1. -/
def alpha (u v w : ℤ) := -(w - 2*v + u)

def fitX (s h start x : ℤ) := s*start + h*x

def fitY (s u v w p q x y : ℤ) :=
  s*u + s*(alpha u v w)*(y-p) + (v-u-(alpha u v w)*(q-p))*x

theorem fit_three (s h start u v w p q : ℤ) :
    fitX s h start 0 = s*start ∧
    fitX s h start s = s*(start+h) ∧
    fitX s h start (2*s) = s*(start+2*h) ∧
    fitY s u v w p q 0 p = s*u ∧
    fitY s u v w p q s q = s*v ∧
    fitY s u v w p q (2*s) (2*q-p-1) = s*w := by
  unfold fitX fitY alpha
  exact ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩

/-- Both shared triples are genuine whenever this vertical factor is nonzero. -/
theorem fit_area (s h start u v w p q : ℤ) (x y : Fin 6 → ℤ) (i j k : Fin 6) :
    GridSeparation.area (fun l => fitX s h start (x l))
      (fun l => fitY s u v w p q (x l) (y l)) i j k =
      h*s*(alpha u v w) * GridSeparation.area x y i j k := by
  unfold GridSeparation.area fitX fitY
  ring

theorem area_after_quadratic (x y : Fin 6 → ℤ) (Q : ℤ) (i j k : Fin 6) :
    GridSeparation.area x (fun l => Q*y l + (x l)^2) i j k =
      Q * GridSeparation.area x y i j k +
      (x j - x i) * (x k - x i) * (x k - x j) := by
  unfold GridSeparation.area
  ring

/-- Small positive Vandermonde contributions keep the signs of nonzero
integral areas and replace every zero area by a strictly positive one. -/
theorem bounded_perturbation (D Q V : ℤ) (hp : 0 < V) (hq : V < Q) :
    Q*D + V ≠ 0 ∧ (D < 0 → Q*D + V < 0) ∧ (0 < D → 0 < Q*D + V) := by
  have hpos : 0 < Q := lt_trans hp hq
  have hn (hd : D < 0) : Q*D + V < 0 := by
    have hd' : D ≤ -1 := by omega
    have h := mul_le_mul_of_nonneg_left hd' hpos.le
    linarith
  have hy (hd : 0 ≤ D) : 0 < Q*D + V := by
    exact add_pos_of_nonneg_of_pos (mul_nonneg hpos.le hd) hp
  exact ⟨by by_cases hd : D < 0
            · exact ne_of_lt (hn hd)
            · exact ne_of_gt (hy (le_of_not_gt hd)),
         hn, fun hd => hy hd.le⟩

def leftX : Fin 6 → ℤ := ![0,2,4,6,7,8]
def leftY : Fin 6 → ℤ := ![-11,1,12,0,2,-1]
def rightX : Fin 6 → ℤ := ![0,1,2,3,5,7]
def rightY : Fin 6 → ℤ := ![6,0,-7,1,-2,2]

def template (x y : Fin 6 → ℤ) : Prop :=
  (∀ i j : Fin 6, i < j → x i < x j) ∧ GridSeparation.generic x y ∧
  x 0 = 0 ∧ x 2 = 2*x 1 ∧ x 5 - x 4 = x 4 - x 3 ∧
  y 2 = 2*y 1-y 0-1 ∧ y 5 - 2*y 4 + y 3 ≠ 0 ∧
  GridSeparation.four x y

theorem templates :
    template leftX leftY ∧ template rightX rightY ∧
    GridSeparation.area leftX leftY 0 1 3 < 0 ∧
    0 < GridSeparation.area rightX rightY 0 1 3 ∧
    GridSeparation.wall leftX = -4 ∧ GridSeparation.wall rightX = 4 := by
  unfold template GridSeparation.generic GridSeparation.four
  decide

end GridGluing

#print axioms GridGluing.fit_three
#print axioms GridGluing.fit_area
#print axioms GridGluing.area_after_quadratic
#print axioms GridGluing.bounded_perturbation
#print axioms GridGluing.templates
