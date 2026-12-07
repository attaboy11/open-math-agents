import EulerFinal
import FinalFromCheck

namespace PackedAntisigma
theorem ranks_of_closed_check (numeric : check 29886160 13 = true) :
    OMA.R_oeis_a231364_R1.H1 ∧ OMA.R_oeis_a231364_R1.H2 := by
  exact both_from_checked_sigma (packedSigma_correct _ _ (by decide) (by decide)) numeric
#print axioms ranks_of_closed_check
end PackedAntisigma
