import MassReindex
namespace Ordered21.Mass
open Finset Check21 Packed21 CutIncidence.MaskCode RegisteredCuts
set_option maxRecDepth 100 in
set_option maxHeartbeats 10000 in
theorem from_audited_mass (f q : ℕ → ℕ) (a : ℕ) (h7 : sevenOK = true)
    (hs : (∑ g ∈ range 8192, sectorMass f 14 g) =
      a * ∑ g ∈ range 8192, sectorMass q 15 g) :
    (∑ t : MaskLevel 21 15, f (enc t.val)) = a * ∑ s : MaskLevel 21 16, q (enc s.val) := by
  have hc := (sum_over_masks f 14 (by decide) h7).symm
  have hf := sum_over_masks q 15 (by decide) h7
  apply native_of_total 21 15 16 a 20 14 15 f q rfl rfl rfl
  exact hc.trans (hs.trans (congrArg (a * ·) hf))

end Ordered21.Mass
