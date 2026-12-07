import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-! A uniform companion-search estimate from summing reciprocal quotients in dyadic blocks. -/
namespace AntisigmaSearch

theorem sum_quotients_dyadic (k b : ℕ) :
    ∑ d ∈ Finset.Ico 1 (2^b), k/d ≤ b*k := by
  induction b with
  | zero => simp
  | succ b ih =>
    have hpos : 0 < 2^b := by positivity
    have hsplit : 2^b ≤ 2^(b+1) := by rw [pow_succ]; omega
    rw [← Finset.sum_Ico_consecutive (f := fun d => k/d) hpos hsplit]
    have hblock : (∑ d ∈ Finset.Ico (2^b) (2^(b+1)), k/d) ≤ k := calc
      _ ≤ ∑ _d ∈ Finset.Ico (2^b) (2^(b+1)), k/(2^b) := by
        exact Finset.sum_le_sum fun d hd => Nat.div_le_div_left (Finset.mem_Ico.mp hd).1 hpos
      _ = 2^b * (k/2^b) := by simp [pow_succ, Nat.mul_two]
      _ ≤ k := by simpa [Nat.mul_comm] using Nat.div_mul_le_self k (2^b)
    simpa [Nat.succ_mul] using Nat.add_le_add ih hblock

theorem sum_divisors_le_dyadic {k b : ℕ} (hk : k < 2^b) :
    ∑ d ∈ k.divisors, d ≤ b*k := by
  have hsub : k.divisors ⊆ Finset.Ico 1 (2^b) := by
    intro d hd
    exact Finset.mem_Ico.mpr ⟨Nat.pos_of_mem_divisors hd, (Nat.divisor_le hd).trans_lt hk⟩
  calc
    _ = ∑ d ∈ k.divisors, k/d := (Nat.sum_div_divisors k id).symm
    _ ≤ ∑ d ∈ Finset.Ico 1 (2^b), k/d := Finset.sum_le_sum_of_subset hsub
    _ ≤ _ := sum_quotients_dyadic _ _
end AntisigmaSearch
