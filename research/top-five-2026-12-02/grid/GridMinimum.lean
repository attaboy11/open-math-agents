import GridFiveTable
import GridPacket

namespace GridMinimum

/-- True means positive signed twice-area of the ordered triple. -/
noncomputable def turn (x y : Fin 5 → ℝ) (a b c : Fin 5) : Bool :=
  decide (0 < GridPacket.D (x a) (x b) (x c) (y a) (y b) (y c))

/-- Positive signed twice-areas of the ten increasing triples, in lexicographic order. -/
noncomputable def signs (x y : Fin 5 → ℝ) (t : Fin 10) : Bool :=
  match t.val with
  | 0 => turn x y 0 1 2
  | 1 => turn x y 0 1 3
  | 2 => turn x y 0 1 4
  | 3 => turn x y 0 2 3
  | 4 => turn x y 0 2 4
  | 5 => turn x y 0 3 4
  | 6 => turn x y 1 2 3
  | 7 => turn x y 1 2 4
  | 8 => turn x y 1 3 4
  | _ => turn x y 2 3 4

/-- Realize the complete five-label orientation pattern at horizontal coordinates
0,1,2,3,4 with integer heights. For a general-position source, a false sign is negative. -/
theorem equal_grid_realization (x y : Fin 5 → ℝ) (hx : StrictMono x) :
    ∃ w : Int × Int × Int, ∀ t : Fin 10,
      if signs x y t then 0 < GridFive.orientationAt w t
      else GridFive.orientationAt w t < 0 := by
  have packet (a b c d : Fin 5) (hab : a < b) (hbc : b < c) (hcd : c < d) :
      GridFive.packet (turn x y a b c) (turn x y a b d) (turn x y a c d) (turn x y b c d) = true :=
    GridPacket.at_most_one_change _ _ _ _ _ _ _ _ (hx hab) (hx hbc) (hx hcd)
  apply GridFive.realize_packets (signs x y)
  · exact packet 0 1 2 3 (by decide) (by decide) (by decide)
  · exact packet 0 1 2 4 (by decide) (by decide) (by decide)
  · exact packet 0 1 3 4 (by decide) (by decide) (by decide)
  · exact packet 0 2 3 4 (by decide) (by decide) (by decide)
  · exact packet 1 2 3 4 (by decide) (by decide) (by decide)

end GridMinimum

#print axioms GridMinimum.equal_grid_realization
