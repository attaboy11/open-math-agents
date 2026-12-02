import Std

namespace DeepCut

/-- A pair of one color requires each opposite-colored point to lie on the appropriate side of its line. -/
def respectsSecant (a b point above : Bool) : Bool :=
  if a == b && point != a then point == above else true

/-- For x-ordered i,j,k the signs "above the other pair's line" are (s, !s, s). -/
def mixedSecants (s i j k : Bool) : Bool :=
  respectsSecant j k i s && respectsSecant i k j (!s) && respectsSecant i j k s

def impliesColor (u v : Bool) : Bool := !u || v

theorem mixedSecants_iff_arcs (s i j k : Bool) :
    mixedSecants s i j k =
      if s then impliesColor j i && impliesColor j k
      else impliesColor i j && impliesColor k j := by
  cases s <;> cases i <;> cases j <;> cases k <;> decide

/-- The signs for (0,0), (1,2), (2,3), (3,5) in lexicographic triple order. -/
def exampleCut (i j k l : Bool) : Bool :=
  mixedSecants false i j k && mixedSecants false i j l &&
  mixedSecants true i k l && mixedSecants true j k l

theorem example_has_secant_cut : exampleCut false true false false = true := by decide

/-- The three nontrivial upper sets in the strict y-order all fail a mixed-secant condition. -/
theorem example_has_no_height_cut :
    exampleCut false false false true = false ∧
    exampleCut false false true true = false ∧
    exampleCut false true true true = false := by decide

end DeepCut
