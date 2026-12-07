import Mass21
import CheckedWeights

namespace ReviewedMask
open RegisteredCuts CutIncidence ElectricalFlow.SupportExtension

/-- Canonical coarse mask mass recovered from the certified column table. -/
theorem coarse_mass (m : MaskLevel 21 15) (h : Check21.checkCol (MaskCode.enc m.val)) :
    maskMass 21 15 (by decide) (by decide) m =
      (844757641728000 : ℚ) * (Check21.col (MaskCode.enc m.val) % 1024 : ℕ) :=
  normalized_mass21 (by decide) m (checkCol_weight h)

/-- Canonical fine mask mass recovered from the certified row table. -/
theorem fine_mass (m : MaskLevel 21 16) (h : Check21.checkRow (MaskCode.enc m.val)) :
    maskMass 21 16 (by decide) (by decide) m =
      (844757641728000 : ℚ) * (Check21.row (MaskCode.enc m.val) % 2048 : ℕ) :=
  normalized_mass21 (by decide) m (checkRow_weight h)

end ReviewedMask
#print axioms ReviewedMask.coarse_mass
#print axioms ReviewedMask.fine_mass
