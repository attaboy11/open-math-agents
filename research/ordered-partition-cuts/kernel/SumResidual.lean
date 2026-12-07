import ExactResidual

/-! The common-denominator arithmetic sum is the total positive rational residual. -/

namespace ElectricalFlow.ExactCertificate
open Finset

/-- The integer load-excess value for a column, with negative excess clipped to zero. -/
def columnNumerator {S : Type*} (rows : Finset S) (A B : S → ℕ) (D L q v muN muD : ℕ) : ℕ :=
  v*(muD*(∑ s ∈ rows, A s*((D-q)*L+B s)) - D*L*min (muD*L) (muN*∑ s ∈ rows, A s))

/-- The corresponding rational excess before clipping. -/
def discrepancy {S : Type*} (rows : Finset S) (A B : S → ℕ) (D L q v muN muD : ℕ) : ℚ :=
  (∑ s ∈ rows, ((v:ℚ)*A s/L)*(1+((B s:ℚ)-q*L)/(D*L))) -
    min (v:ℚ) ((muN:ℚ)/muD*((v:ℚ)*(∑ s ∈ rows,(A s:ℚ))/L))

theorem total_positive_residual {S T : Type*} (cols : Finset T) (rows : T → Finset S)
    (A B : S → ℕ) (D L : ℕ) (q v : T → ℕ) (muN muD : ℕ)
    (hD : 0 < D) (hL : 0 < L) (hq : ∀ t ∈ cols, q t ≤ D) (hm : 0 < muD) :
    (∑ t ∈ cols, max 0 (discrepancy (rows t) A B D L (q t) (v t) muN muD)) =
      ((∑ t ∈ cols, columnNumerator (rows t) A B D L (q t) (v t) muN muD : ℕ) : ℚ) /
        ((D:ℚ)*L^2*muD) := by
  have hK : (D:ℚ)*L^2*muD ≠ 0 := by positivity
  apply (eq_div_iff hK).2
  rw [mul_comm, mul_sum, Nat.cast_sum]
  exact sum_congr rfl (fun t ht => scaled_positive_residual (rows t) A B D L (q t) (v t)
    muN muD hD hL (hq t ht) hm)

end ElectricalFlow.ExactCertificate
