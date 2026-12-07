import Mathlib
/-! Connectivity of adjacent levels in the Boolean lattice by one-cut exchanges. -/
namespace MaskConnected
open Finset

variable {α : Type*} [DecidableEq α]
abbrev Level (U : Finset α) (k : ℕ) := ↥(U.powersetCard k)

def edge {U : Finset α} {k : ℕ} (s : Level U (k+1)) (t : Level U k) : Prop :=
  ∃ j ∈ s.val, t.val = s.val.erase j

def step {U : Finset α} {k : ℕ} : Level U (k+1) ⊕ Level U k → Level U (k+1) ⊕ Level U k → Prop
  | .inl s,.inr t | .inr t,.inl s => edge s t
  | _,_ => False

private theorem coarse_path {U : Finset α} {k : ℕ} (s t : Level U k) :
    Relation.ReflTransGen step (Sum.inr s) (Sum.inr t) := by
  classical
  by_cases h : s = t
  · subst t
    exact .refl
  · have hs := Finset.mem_powersetCard.mp s.property
    have ht := Finset.mem_powersetCard.mp t.property
    have hst : s.val ≠ t.val := fun hval => h (Subtype.ext hval)
    obtain ⟨i, hi⟩ := Finset.sdiff_nonempty.mpr
      (fun hsub => hst (Finset.eq_of_subset_of_card_le hsub (by omega)))
    obtain ⟨j, hj⟩ := Finset.sdiff_nonempty.mpr
      (fun hsub => hst (Finset.eq_of_subset_of_card_le hsub (by omega)).symm)
    obtain ⟨his,hit⟩ := Finset.mem_sdiff.mp hi
    obtain ⟨hjt,hjs⟩ := Finset.mem_sdiff.mp hj
    let f : Level U (k+1) := ⟨insert j s.val, Finset.mem_powersetCard.mpr
        ⟨Finset.insert_subset (ht.1 hjt) hs.1, by simp [hjs,hs.2]⟩⟩
    let c : Level U k := ⟨f.val.erase i, Finset.mem_powersetCard.mpr
      ⟨Finset.Subset.trans (Finset.erase_subset ..) (Finset.mem_powersetCard.mp f.property).1, by
        have hif : i ∈ f.val := Finset.mem_insert_of_mem his
        rw [Finset.card_erase_of_mem hif,(Finset.mem_powersetCard.mp f.property).2]
        omega⟩⟩
    have first : step (Sum.inr s) (.inl f) := ⟨j, Finset.mem_insert_self .., by simp [f,hjs]⟩
    have second : step (Sum.inl f) (.inr c) := ⟨i, Finset.mem_insert_of_mem his, rfl⟩
    have diff : c.val \ t.val = (s.val \ t.val).erase i := by
      ext a
      simp [c,f,Finset.mem_sdiff,Finset.mem_erase,Finset.mem_insert]
      grind
    exact (Relation.ReflTransGen.single first).trans
      ((Relation.ReflTransGen.single second).trans (coarse_path c t))
termination_by (s.val \ t.val).card
decreasing_by
  rw [diff]
  exact Finset.card_erase_lt_of_mem hi

theorem from_coarse {U : Finset α} {k : ℕ} (ref : Level U k)
    (v : Level U (k+1) ⊕ Level U k) :
    Relation.ReflTransGen step (Sum.inr ref) v := by
  cases v with
  | inr t => exact coarse_path ref t
  | inl s =>
    have hs := Finset.mem_powersetCard.mp s.property
    have hcard : 0<s.val.card := by omega
    obtain ⟨i,hi⟩ := Finset.card_pos.mp hcard
    let t : Level U k := ⟨s.val.erase i, Finset.mem_powersetCard.mpr
      ⟨(Finset.erase_subset ..).trans hs.1, by simp [Finset.card_erase_of_mem hi,hs.2]⟩⟩
    exact (coarse_path ref t).tail (show step (Sum.inr t) (.inl s) from ⟨i,hi,rfl⟩)

end MaskConnected
