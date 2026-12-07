import Newton

namespace LowBitInverse

/-- Recover the packed coefficient stream P once D*P=N modulo the truncation. -/
theorem recover {D b N P : ℕ} (odd : D%2 = 1)
    (model : D*P ≡ N [MOD 2^b]) : (N*inverse D b) % 2^b = P % 2^b := by
  have h := (model.symm.mul_right (inverse D b))
  have cancel := (inverse_modEq D b odd).mul_left P
  have eq : D*P*inverse D b = P*(D*inverse D b) := by ac_rfl
  rw [eq] at h
  simpa only [Nat.mul_one, Nat.ModEq] using h.trans cancel

end LowBitInverse
#print axioms LowBitInverse.recover
