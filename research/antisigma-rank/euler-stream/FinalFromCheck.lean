import MaskAdapter

/-! The full packed arithmetic verdict and its divisor-sum interpretation imply both registered ranks. -/
namespace PackedAntisigma

theorem both_from_checked_sigma {h : ℕ}
    (semantic : packedSigma 29886160 h = AntisigmaPacked.pack (29886161+4)
      (ArithmeticFunction.sigma 1))
    (numeric : check 29886160 h = true) :
    OMA.R_oeis_a231364_R1.H1 ∧ OMA.R_oeis_a231364_R1.H2 := by
  simp only [check,Bool.and_eq_true,beq_iff_eq,matchMask_eq_bandMask,expected1_full] at numeric
  obtain ⟨⟨⟨one,two⟩,three⟩,four⟩ := numeric
  apply AntisigmaPacked.both_from_packed semantic one _ three four
  simpa only [AntisigmaPacked.laneFlag,Nat.mul_zero,Nat.zero_add] using two

#print axioms both_from_checked_sigma
end PackedAntisigma
