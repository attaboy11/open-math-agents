import FullMaskEquivalence
import OMAReductions.R_mo_515645_R1_H2_R1_H1_R1

/-! Transfer to the exact small-rank child of nickpon's proposed reduction #159306. -/
namespace Ordered21
open RegisteredCuts ElectricalFlow.SupportExtension

private theorem cut_to_join (n k : ℕ) (h : flowSystem n k cutEdge) :
    flowSystem n k (fun s t => 0 < mass t ∧ 0 < mass s ∧ Joined t s) := by
  have he : (fun (s : Fin (k+1) → Fin (n+1)) (t : Fin k → Fin (n+1)) =>
      0 < mass t ∧ 0 < mass s ∧ Joined t s) = cutEdge := by
    funext s t
    exact propext (registered_joins_iff_cut t s)
  rwa [he]

theorem to_proposed_small (h : maskSystem 21 15 (by decide) (by decide)) :
    OMA.R_mo_515645_R1_H2_R1_H1_R1.H1 := by
  exact cut_to_join 21 15 ((RegisteredCuts.native_iff_mask_system (by decide) (by decide)).mpr h)

theorem to_proposed_large (h : maskSystem 32 23 (by decide) (by decide)) :
    OMA.R_mo_515645_R1_H2_R1_H1_R1.H2 := by
  exact cut_to_join 32 23 ((RegisteredCuts.native_iff_mask_system (by decide) (by decide)).mpr h)

#print axioms to_proposed_small
end Ordered21
