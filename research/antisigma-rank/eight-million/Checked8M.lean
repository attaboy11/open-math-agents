import NumeralFast8000000
import Alias

theorem legacyPackedCheckEightMillion : PackedAntisigma.check 8000000 12 = true :=
  (PackedAntisigma.fastCheck_eq 8000000 12).symm.trans packedCheck8000000

#print axioms legacyPackedCheckEightMillion
