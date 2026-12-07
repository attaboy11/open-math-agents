import FirstEight
open OMA.S_oeis_a231364
example : Nat.nth P 0 = 1 ∧ Nat.nth P 1 = 2 ∧ Nat.nth P 2 = 5 ∧ Nat.nth P 3 = 6 ∧
    Nat.nth P 4 = 8585 ∧ Nat.nth P 5 = 8586 ∧ Nat.nth P 6 = 16119 ∧ Nat.nth P 7 = 16120 :=
  AntisigmaPacked.first_eight
#print axioms AntisigmaPacked.first_eight
