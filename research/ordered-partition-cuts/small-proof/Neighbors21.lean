import CheckerNeighbors
import MaskSystem

/-! Incidence sums indexed by the actual neighboring subtypes of 21-element cuts. -/
namespace Ordered21
open RegisteredCuts Finset CutIncidence.MaskCode
open ElectricalFlow.SupportExtension
open scoped Classical

abbrev Fine := MaskLevel 21 16
abbrev Coarse := MaskLevel 21 15

def eraseCol (s : Fine) (i : ℕ) (hi : i∈s.val) : Coarse :=
  ⟨s.val.erase i, mem_powersetCard.mpr ⟨(erase_subset ..).trans (mem_powersetCard.mp s.property).1,
    by rw [card_erase_of_mem hi,(mem_powersetCard.mp s.property).2]⟩⟩

def addRow (t : Coarse) (i : ℕ) (hi : i ∈ range 20 \ t.val) : Fine :=
  ⟨insert i t.val,mem_powersetCard.mpr ⟨Finset.insert_subset (mem_sdiff.mp hi).1 (mem_powersetCard.mp t.property).1,
    by rw [card_insert_of_notMem (mem_sdiff.mp hi).2,(mem_powersetCard.mp t.property).2]⟩⟩

noncomputable def cols (s : Fine) := univ.filter fun t : Coarse => maskEdge s t
noncomputable def rows (t : Coarse) := univ.filter fun s : Fine => maskEdge s t

theorem mem_cols {s : Fine} {t : Coarse} : t∈cols s ↔ maskEdge s t := by simp [cols]
theorem mem_rows {s : Fine} {t : Coarse} : s∈rows t ↔ maskEdge s t := by simp [rows]

theorem erase_sum {α : Type*} [AddCommMonoid α] (s : Fine) (f : Finset ℕ → α) :
    ∑ i ∈ s.val, f (s.val.erase i) = ∑ t ∈ cols s, f t.val := by
  apply Finset.sum_bij (eraseCol s)
  · intro i hi; exact mem_cols.mpr ⟨i,hi,rfl⟩
  · intro i hi j hj h
    by_contra hne
    have hm : i ∈ (eraseCol s j hj).val := Finset.mem_erase.mpr ⟨hne,hi⟩
    rw [← h] at hm
    exact (Finset.notMem_erase i s.val) hm
  · intro t ht
    obtain ⟨i,hi,h⟩ := mem_cols.mp ht
    exact ⟨i,hi,Subtype.ext h.symm⟩
  · intro i hi; rfl

theorem insert_sum {α : Type*} [AddCommMonoid α] (t : Coarse) (f : Finset ℕ → α) :
    ∑ i ∈ range 20 \ t.val, f (insert i t.val) = ∑ s ∈ rows t, f s.val := by
  apply Finset.sum_bij (addRow t)
  · intro i hi; exact mem_rows.mpr ⟨i,mem_insert_self .., by simp [addRow,(mem_sdiff.mp hi).2]⟩
  · intro i hi j hj h
    have hm : i∈(addRow t i hi).val := mem_insert_self ..
    rw [h] at hm
    exact (mem_insert.mp hm).resolve_right (mem_sdiff.mp hi).2
  · intro s hs
    obtain ⟨i,hi,he⟩ := mem_rows.mp hs
    have hmiss : i∈range 20 \ t.val := mem_sdiff.mpr ⟨(mem_powersetCard.mp s.property).1 hi,
      by rw [he]; simp⟩
    exact ⟨i,hmiss,Subtype.ext (by simp [addRow,he,insert_erase hi])⟩
  · intro i hi; rfl

end Ordered21
