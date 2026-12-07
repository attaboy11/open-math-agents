import MaskSystem
import MaskMass
import MaskWeights

/-! The numeric certificate uses a common scale in both adjacent levels. -/
namespace RegisteredCuts
open CutIncidence ElectricalFlow.SupportExtension

theorem normalized_mass21 {k z : ℕ} (hk : 0<k) (m : MaskLevel 21 k)
    (hz : z * Check21.partProd 20 (MaskCode.enc m.val) 1 = 60480) :
    maskMass 21 k (by decide) hk m = (844757641728000 : ℚ) * z := by
  let s := (vertexMask 21 k (by decide) hk).symm m
  let L := tupleParts 21 k s
  have he : mask L.val = m.val := by
    change mask (parts s.val) = m.val
    rw [← vertexMask_val (by decide) hk s]
    exact congrArg Subtype.val (Equiv.apply_symm_apply (vertexMask 21 k (by decide) hk) m)
  have hp : z * Check21.partProd 20 (MaskCode.enc (mask L.val)) 1 = 60480 := he ▸ hz
  have val := ReviewedMask.weight21 L.val L.property.1 L.property.2.1 hp
  unfold maskMass
  rw [mass_of_mask_list (by decide) hk m L.val L.property.1 L.property.2.1 he]
  exact_mod_cast val

end RegisteredCuts

#print axioms RegisteredCuts.normalized_mass21
