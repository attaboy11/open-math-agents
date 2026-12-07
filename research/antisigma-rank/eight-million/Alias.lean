import PackedFast

namespace PackedAntisigma

theorem negpart_odd {a b k : ℕ} (ha : a % 2 = 1) (hb : b % 2 = 0) (hk : 0 < k) :
    negpart a b k % 2 = 1 := by
  have d : 2 ∣ 2^k := by exact dvd_pow_self _ (Nat.ne_of_gt hk)
  have ev := Nat.mod_eq_zero_of_dvd d
  have eq (x : ℕ) : (x &&& mask k) % 2 = x%2 := by
    rw [mask, Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ d]
  unfold negpart
  split_ifs with ord
  · rw [eq]; omega
  · rw [eq, Nat.one_shiftLeft]
    have er := eq (b-a)
    have bound : ((b-a) &&& mask k) < 2^k := by
      rw [mask,Nat.one_shiftLeft,Nat.and_two_pow_sub_one_eq_mod]
      apply Nat.mod_lt
      positivity
    omega

theorem fastSigma_eq (N h : ℕ) : fastSigma N h = packedSigma N h := by
  unfold fastSigma packedSigma
  dsimp only
  rw [LowBitInverse.fast_eq_inverse]
  apply negpart_odd
  · simp [Nat.shiftLeft_eq,Nat.add_mod,Nat.mul_mod]
  · simp [Nat.shiftLeft_eq,Nat.mul_mod]
  · omega

theorem fastCheck_eq (N h : ℕ) : fastCheck N h = check N h := by
  unfold fastCheck check
  rw [fastSigma_eq]
end PackedAntisigma

#print axioms PackedAntisigma.fastCheck_eq
