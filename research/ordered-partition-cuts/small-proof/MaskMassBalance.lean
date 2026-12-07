import MassCombination
namespace Ordered21.Mass
open Finset Check21 Packed21 CutIncidence.MaskCode RegisteredCuts
private theorem compose_pointwise (f q : ℕ → ℕ)
    (hc : ∀ t : MaskLevel 21 15, (checkedCap (enc t.val)-1) = f (enc t.val))
    (hr : ∀ s : MaskLevel 21 16, q (enc s.val) = row (enc s.val)%2048)
    (h7 : sevenOK = true)
    (hs : (∑ g ∈ range 8192, sectorMass f 14 g) =
        (capDen*scale) * ∑ g ∈ range 8192, sectorMass q 15 g) :
    (∑ t : MaskLevel 21 15, (checkedCap (enc t.val)-1)) =
      capDen*scale * ∑ s : MaskLevel 21 16, row (enc s.val)%2048 := by
  calc
    _ = ∑ t : MaskLevel 21 15, f (enc t.val) := sum_congr rfl (fun t _ => hc t)
    _ = (capDen*scale) * ∑ s : MaskLevel 21 16, q (enc s.val) :=
      from_audited_mass f q (capDen*scale) h7 hs
    _ = _ := congrArg ((capDen*scale) * ·) (sum_congr rfl (fun s _ => hr s))

/-- The true collection of all fine masks contributes exactly the scaled
clipped demand of all coarse masks. The numerical Boolean assumptions are
the output of the independent kernel replay. -/
theorem native_mask_balance (ha : sectorTree 13 0 = true) (ht : sumTree 10 0 = true)
    (hm : massOK = true) (h7 : sevenOK = true) :
    (∑ t : MaskLevel 21 15, (checkedCap (enc t.val)-1)) =
      capDen*scale * ∑ s : MaskLevel 21 16, row (enc s.val)%2048 :=
  compose_pointwise (fun t => checkedCap t-1) (fun s => row s%2048) (fun _ => rfl) (fun _ => rfl) h7
    (sector_balance ha ht hm)

end Ordered21.Mass
