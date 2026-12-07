import Neighbors
import LocalAudit

/-! A certified finite antisigma census for the initial OEIS terms. -/
namespace AntisigmaPrefix
open OMA.S_oeis_a231364 Finset ArithmeticFunction

open AntisigmaCensus

theorem missing_misprint : ¬P 16020 := by
  intro hp
  obtain ⟨_,k,hk,positive,distinct,same⟩ := (P_iff_four_neighborhood (by decide : 16020 ≤ 29886160)).mp hp
  have rangeK : 16016 ≤ k ∧ k ≤ 16024 := Finset.mem_Icc.mp hk
  have h : evalA k = evalA 16020 := by rwa [evalA_eq positive, evalA_eq (by decide : 0 < 16020)]
  have check : ∀ i : Fin 9, 16016+i.val ≠ 16020 → evalA (16016+i.val) ≠ evalA 16020 := by
    decide +kernel
  let i : Fin 9 := ⟨k-16016,by omega⟩
  have eq : 16016+i.val = k := by dsimp [i]; omega
  exact check i (eq ▸ distinct) (eq ▸ h)

end AntisigmaPrefix
