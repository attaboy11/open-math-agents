import SixSigns
import GridPacket

namespace SixPointAtlas

/-- The twenty strict counterclockwise tests indexed by increasing triples in lexicographic order. -/
noncomputable def turn (x y : Fin 6 → ℝ) (a b c : Fin 6) : Bool :=
  decide (0 < GridPacket.D (x a) (x b) (x c) (y a) (y b) (y c))

noncomputable def orientations (x y : Fin 6 → ℝ) (t : Fin 20) : Bool :=
  let (a,b,c) := SixRealization.tripleAt t
  turn x y a b c

/-- Every six-point labeled general-position configuration with increasing horizontal
coordinates has its complete strict orientation signs realized on one of two integer grids.
For a collinear source triple, the false bit is consistently resolved to a negative area. -/
theorem realizes_every_order_type (x y : Fin 6 → ℝ) (hx : StrictMono x) :
    ∃ (g : Fin 2) (h : Fin 6 → Int), ∀ t : Fin 20,
      SixRealization.strictSign (orientations x y t)
        (SixRealization.areaAt (SixRealization.gridX g) h t) := by
  have packet (a b c d : Fin 6) (hab : a < b) (hbc : b < c) (hcd : c < d) :
      SixPackets.packet (turn x y a b c) (turn x y a b d) (turn x y a c d) (turn x y b c d) = true :=
    GridPacket.at_most_one_change _ _ _ _ _ _ _ _ (hx hab) (hx hbc) (hx hcd)
  apply SixRealization.realize_packets (orientations x y)
  · exact packet 0 1 2 3 (by decide) (by decide) (by decide)
  · exact packet 0 1 2 4 (by decide) (by decide) (by decide)
  · exact packet 0 1 2 5 (by decide) (by decide) (by decide)
  · exact packet 0 1 3 4 (by decide) (by decide) (by decide)
  · exact packet 0 1 3 5 (by decide) (by decide) (by decide)
  · exact packet 0 1 4 5 (by decide) (by decide) (by decide)
  · exact packet 0 2 3 4 (by decide) (by decide) (by decide)
  · exact packet 0 2 3 5 (by decide) (by decide) (by decide)
  · exact packet 0 2 4 5 (by decide) (by decide) (by decide)
  · exact packet 0 3 4 5 (by decide) (by decide) (by decide)
  · exact packet 1 2 3 4 (by decide) (by decide) (by decide)
  · exact packet 1 2 3 5 (by decide) (by decide) (by decide)
  · exact packet 1 2 4 5 (by decide) (by decide) (by decide)
  · exact packet 1 3 4 5 (by decide) (by decide) (by decide)
  · exact packet 2 3 4 5 (by decide) (by decide) (by decide)

end SixPointAtlas

#print axioms SixPointAtlas.realizes_every_order_type
