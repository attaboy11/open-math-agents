import WeightedMasks

namespace RegisteredCuts
open Finset
open scoped Classical

theorem mass_of_supported {n k : ℕ} (s : Vertex n k) :
    mass s.val = ((n.factorial / ((parts s.val).map Nat.factorial).prod : ℕ) : ℚ) := by
  unfold mass
  rw [if_pos (show (∀ i, 0<(s.val i).val) ∧ ∑ i,(s.val i).val=n from s.property)]
  congr 2
  simp [parts,List.map_ofFn,List.prod_ofFn]

/-- Evaluate the native mass of a subset from any concrete list of positive
run lengths with that subset. The zero-based position of each cut determines
the runs uniquely. -/
theorem mass_of_mask_list {n k : ℕ} (hn : 0<n) (hk : 0<k) (m : MaskLevel n k)
    (L : List ℕ) (hpos : ∀ a ∈ L, 0<a) (hsum : L.sum=n)
    (hmask : CutIncidence.mask L=m.val) :
    mass ((vertexMask n k hn hk).symm m).val =
      ((n.factorial / (L.map Nat.factorial).prod : ℕ) : ℚ) := by
  let s := (vertexMask n k hn hk).symm m
  have hm : CutIncidence.mask (parts s.val)=m.val := by
    rw [← vertexMask_val hn hk s,show vertexMask n k hn hk s=m from Equiv.apply_symm_apply _ _]
  have hsub (i : ℕ) (hi : i ∈ m.val) : i<n-1 :=
    mem_range.mp ((mem_powersetCard.mp m.property).1 hi)
  have u := CutIncidence.exists_unique_parts_of_mask n m.val hsub
  have hL : parts s.val=L := u.unique
    ⟨(tupleParts n k s).property.1,(tupleParts n k s).property.2.1,hm⟩
    ⟨hpos,hsum,hmask⟩
  exact (mass_of_supported s).trans (by rw [hL])

end RegisteredCuts
