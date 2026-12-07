import CutLevels

/-! A finite Boolean-lattice model for each nonempty-size level of positive compositions. -/
namespace CutIncidence

abbrev PositiveParts (n k : ℕ) := {L : List ℕ // (∀ a ∈ L, 0<a) ∧ L.sum=n ∧ L.length=k}

/-- For total `n>0`, send each `k`-part composition to its `(k-1)` occupied bits among `n-1`. -/
noncomputable def levelEquiv (n k : ℕ) (hn : 0<n) (hk : 0<k) :
    PositiveParts n k ≃ ↥((Finset.range (n-1)).powersetCard (k-1)) := by
  let f (L : PositiveParts n k) : ↥((Finset.range (n-1)).powersetCard (k-1)) :=
    ⟨mask L.val, Finset.mem_powersetCard.mpr ⟨fun _ hi => Finset.mem_range.mpr (L.property.2.1 ▸ mask_range hi),
      (card_mask L.val L.property.1).trans (congrArg (·-1) L.property.2.2)⟩⟩
  apply Equiv.ofBijective f
  constructor
  · intro A B h
    have hm : mask A.val=mask B.val := congrArg Subtype.val h
    have hsub (i : ℕ) (hi : i ∈ mask B.val) : i<n-1 := B.property.2.1 ▸ mask_range hi
    apply Subtype.ext
    exact (exists_unique_parts_of_mask n (mask B.val) hsub).unique
      ⟨A.property.1,A.property.2.1,hm⟩ ⟨B.property.1,B.property.2.1,rfl⟩
  · rintro ⟨S,hs⟩
    obtain ⟨hsub,hcard⟩ := Finset.mem_powersetCard.mp hs
    obtain ⟨L,hL,_⟩ := exists_unique_parts_of_mask n S (fun i hi => Finset.mem_range.mp (hsub hi))
    obtain ⟨hpos,hSum,hMask⟩ := hL
    have hsize := card_mask L hpos
    rw [hMask,hcard] at hsize
    have hl : 0 < L.length := by cases L <;> simp_all
    exact ⟨⟨L,hpos,hSum,by omega⟩,Subtype.ext hMask⟩

/-- The number of possible ordered size profiles with `k` blocks. -/
theorem card_parts (n k : ℕ) (hn : 0<n) (hk : 0<k) :
    Nat.card (PositiveParts n k) = (n-1).choose (k-1) := by
  rw [Nat.card_congr (levelEquiv n k hn hk), Nat.card_eq_fintype_card, Fintype.card_coe,
    Finset.card_powersetCard,Finset.card_range]

theorem graph21_level_sizes :
    Nat.card (PositiveParts 21 16)=15504 ∧ Nat.card (PositiveParts 21 15)=38760 := by
  simp only [card_parts _ _ (by decide : 0<21) (by decide : 0<16),
    card_parts _ _ (by decide : 0<21) (by decide : 0<15)]
  decide

end CutIncidence
