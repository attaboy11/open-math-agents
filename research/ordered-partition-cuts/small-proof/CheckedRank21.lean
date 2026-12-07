import FixedRank21
import MaskMassBalance
import ProposedStep

set_option maxRecDepth 1200
set_option maxHeartbeats 35000
namespace Ordered21
open RegisteredCuts ElectricalFlow.SupportExtension

private theorem sum_w_eq :
    (∑ s : RegisteredCuts.MaskLevel 21 16, Check21.row (CutIncidence.MaskCode.enc s.val)%2048) = ∑ s : Fine, w s := by
  apply Finset.sum_congr rfl
  intro s _
  rfl

private theorem sum_cap_eq :
    (∑ t : Coarse, (Check21.checkedCap (CutIncidence.MaskCode.enc t.val)-1)) =
    ∑ t : RegisteredCuts.MaskLevel 21 15, (Check21.checkedCap (CutIncidence.MaskCode.enc t.val)-1) := by
  apply Finset.sum_congr rfl
  intro t _
  rfl

private theorem transport_values {a b f g m n : ℕ} (ha : a=b) (h : b = m*g)
    (hn : m=n) (hg : g=f) : a = n*f := ha.trans (h.trans (congrArg₂ (· * ·) hn hg))

theorem small_system_of_booleans (ha : Check21.sectorTree 13 0 = true)
    (ht : Check21.sumTree 10 0 = true) (hm : Check21.massOK = true)
    (h7 : Check21.sevenOK = true) : maskSystem 21 15 (by decide) (by decide) := by
  refine fixed_rank_from_totals (row_covered h7 ha) (col_covered h7 ha) ?_
  exact transport_values sum_cap_eq (Mass.native_mask_balance ha ht hm h7)
    (show Packed21.capDen * Packed21.scale = M*R from rfl) sum_w_eq

/-- The exact small-rank child proposed in upstream PR 159306. -/
theorem proposed_small_of_booleans (ha : Check21.sectorTree 13 0 = true)
    (ht : Check21.sumTree 10 0 = true) (hm : Check21.massOK = true)
    (h7 : Check21.sevenOK = true) : OMA.R_mo_515645_R1_H2_R1_H1_R1.H1 :=
  to_proposed_small (small_system_of_booleans ha ht hm h7)

#print axioms small_system_of_booleans
#print axioms proposed_small_of_booleans
end Ordered21
