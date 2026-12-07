import RegisteredCuts
import RankFilter

namespace RegisteredCuts

/-- Reindex exactly the registered problem, then use the independently checked
Stirling-number filter from the Dec 3 archive. -/
theorem registered_H1_iff_two_cut_systems : OMA.R_mo_515645_R1_H2_R1.H1 ↔
    flowSystem 21 15 cutEdge ∧ flowSystem 32 23 cutEdge := by
  rw [registered_H1_iff_cut_system]
  constructor
  · intro h
    have small := (RankFilter.exceptional_ranks 21 15).mpr (.inl ⟨rfl,rfl⟩)
    have large := (RankFilter.exceptional_ranks 32 23).mpr (.inr ⟨rfl,rfl⟩)
    exact ⟨h _ _ small.1 small.2.1 small.2.2.1 small.2.2.2,
      h _ _ large.1 large.2.1 large.2.2.1 large.2.2.2⟩
  · rintro ⟨small,large⟩ n k hk hr hl hu
    rcases (RankFilter.exceptional_ranks n k).mp ⟨hk,hr,hl,hu⟩ with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact small
    · exact large

end RegisteredCuts
