import Cutoff
import SigmaCensus
import All

/-! Every collision in the registered computation has nearby endpoints. -/
namespace OMA.S_oeis_a231364
open Finset ArithmeticFunction

theorem sigma_ge_self_add_one {n : ℕ} (hn : 1 < n) : n+1 ≤ sigma 1 n := by
  have hpos : n ≠ 0 := by omega
  have sub : ({1,n} : Finset ℕ) ⊆ n.divisors := by
    intro d hd
    simp only [mem_insert,mem_singleton] at hd
    rcases hd with rfl | rfl <;> simp [hpos]
  have h := Finset.sum_le_sum_of_subset (f := fun d : ℕ => d) sub
  simpa [sigma_one_apply, Nat.ne_of_lt hn, add_comm] using h

theorem mate_within_four {n k : ℕ} (hn : 0 < n) (bound : n ≤ 29886160)
    (hk : 92 ≤ k) (same : antisigma k = antisigma n) : k ≤ n+4 := by
  have coarse := collision_mate_le_double hn same
  have sig := AntisigmaSearch.sigmaPrimorialBound (k := k) (by omega) (by omega)
  rw [← sigma_one_apply] at sig
  have tn := AntisigmaCensus.ant_sigma hn
  have tk := AntisigmaCensus.ant_sigma (n := k) (by omega)
  rw [same] at tk
  have hs := sigma_ge_self_add_one (n := n) (by omega)
  by_contra! far
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show n+5 ≤ k by omega)
  have poly : 12 * k + (n+1)*n ≤ (k+1)*k + 2*(n+1) + 28 := by
    rw [he]
    nlinarith [Nat.mul_le_mul_right e hn]
  omega

private theorem small_collision : ∀ (a b : Fin 92), 0 < a.val →
    antisigma b.val = antisigma a.val → b.val ≤ a.val + 4 := by decide +kernel

theorem all_mates_within_four {n k : ℕ} (hn : 0 < n) (bound : n ≤ 29886160)
    (same : antisigma k = antisigma n) : k ≤ n+4 := by
  by_cases hk : 92 ≤ k
  · exact mate_within_four hn bound hk same
  by_cases h : k ≤ n+4
  · exact h
  exact small_collision ⟨n,by omega⟩ ⟨k,by omega⟩ hn same

theorem P_iff_four_neighborhood {n : ℕ} (bound : n ≤ 29886160) :
    P n ↔ 0 < n ∧ ∃ k ∈ Finset.Icc (n-4) (n+4),
      0 < k ∧ k ≠ n ∧ antisigma k = antisigma n := by
  constructor
  · rintro ⟨hn,k,hk,other,same⟩
    have upper := all_mates_within_four hn bound same
    have lower : n ≤ k + 4 := by
      by_cases h : k ≤ n
      · exact all_mates_within_four hk (h.trans bound) same.symm
      · omega
    exact ⟨hn,k,Finset.mem_Icc.mpr ⟨by omega,upper⟩,hk,other,same⟩
  · rintro ⟨hn,k,_,hk,other,same⟩
    exact ⟨hn,k,hk,other,same⟩

end OMA.S_oeis_a231364
