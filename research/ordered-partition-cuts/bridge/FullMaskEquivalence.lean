import TwoRankCuts
import SupportRestriction
import MaskSystem

namespace RegisteredCuts
open ElectricalFlow.SupportExtension

/-- The native tuple system and the fixed-cardinality Boolean subset system
admit precisely the same existence claim. -/
theorem native_iff_mask_system {n k : ℕ} (hn : 0<n) (hk : 0<k) :
    flowSystem n k cutEdge ↔ maskSystem n k hn hk :=
  (native_iff_supported n k).trans (supported_iff_mask_system n k hn hk)

/-- Exact equivalent form of the originally registered H1 for MO 515645. -/
theorem registered_H1_iff_two_mask_systems :
    OMA.R_mo_515645_R1_H2_R1.H1 ↔
      maskSystem 21 15 (by decide) (by decide) ∧ maskSystem 32 23 (by decide) (by decide) :=
  registered_H1_iff_two_cut_systems.trans
    (and_congr (native_iff_mask_system (by decide) (by decide)) (native_iff_mask_system (by decide) (by decide)))

end RegisteredCuts
