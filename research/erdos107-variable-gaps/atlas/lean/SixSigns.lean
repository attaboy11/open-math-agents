import SixRealization

namespace SixRealization

private def encode (s : Fin 20 → Bool) : Fin (2^20) :=
  ⟨(BitVec.ofBoolListLE (List.ofFn s)).toNat, by simpa using (BitVec.ofBoolListLE (List.ofFn s)).isLt⟩

private theorem encode_bit (s : Fin 20 → Bool) (i : Fin 20) : (encode s).val.testBit i.val = s i := by
  unfold encode
  rw [BitVec.testBit_toNat, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by simp), Option.getD_some, List.getElem_ofFn]

private theorem encode_natBit (s : Fin 20 → Bool) (i : Nat) (hi : i < 20) :
    (encode s).val.testBit i = s ⟨i, hi⟩ := encode_bit s ⟨i, hi⟩

/-- The two grids suffice for every signature that meets the fifteen four-point packet conditions. -/
theorem realize_packets (s : Fin 20 → Bool)
    (h0 : SixPackets.packet (s 0) (s 1) (s 4) (s 10) = true)
    (h1 : SixPackets.packet (s 0) (s 2) (s 5) (s 11) = true)
    (h2 : SixPackets.packet (s 0) (s 3) (s 6) (s 12) = true)
    (h3 : SixPackets.packet (s 1) (s 2) (s 7) (s 13) = true)
    (h4 : SixPackets.packet (s 1) (s 3) (s 8) (s 14) = true)
    (h5 : SixPackets.packet (s 2) (s 3) (s 9) (s 15) = true)
    (h6 : SixPackets.packet (s 4) (s 5) (s 7) (s 16) = true)
    (h7 : SixPackets.packet (s 4) (s 6) (s 8) (s 17) = true)
    (h8 : SixPackets.packet (s 5) (s 6) (s 9) (s 18) = true)
    (h9 : SixPackets.packet (s 7) (s 8) (s 9) (s 19) = true)
    (h10 : SixPackets.packet (s 10) (s 11) (s 13) (s 16) = true)
    (h11 : SixPackets.packet (s 10) (s 12) (s 14) (s 17) = true)
    (h12 : SixPackets.packet (s 11) (s 12) (s 15) (s 18) = true)
    (h13 : SixPackets.packet (s 13) (s 14) (s 15) (s 19) = true)
    (h14 : SixPackets.packet (s 16) (s 17) (s 18) (s 19) = true) :
    ∃ (g : Fin 2) (y : Fin 6 → Int), ∀ t : Fin 20, strictSign (s t) (areaAt (gridX g) y t) := by
  have hv : SixPackets.valid (encode s).val = true := by
    simp only [SixPackets.valid, SixPackets.check, encode_natBit, Nat.reduceLT, Bool.and_eq_true]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h14, h13⟩, h12⟩, h10⟩, h11⟩, h9⟩, h8⟩, h6⟩, h7⟩, h5⟩, h3⟩, h4⟩, h0⟩, h1⟩, h2⟩
  obtain ⟨g, y, h⟩ := two_grid_realization (encode s).val (encode s).isLt hv
  exact ⟨g, y, fun t => by simpa only [encode_bit] using h t⟩

#print axioms realize_packets

end SixRealization
