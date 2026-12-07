import OMAStatements.S_oeis_a231364

/-! A uniform bound on the mate in an antisigma collision. -/
namespace OMA.S_oeis_a231364

theorem antisigma_le_sq (n : ℕ) : antisigma n ≤ n * n := by
  unfold antisigma
  calc
    _ ≤ ∑ i ∈ Finset.Icc 1 n, i := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ ≤ ∑ _i ∈ Finset.Icc 1 n, n := by
      apply Finset.sum_le_sum
      intro i hi
      exact (Finset.mem_Icc.mp hi).2
    _ = n * n := by simp [Nat.card_Icc]

theorem antisigma_strict_after_double {n k : ℕ} (hn : 0 < n) (hk : 2*n < k) :
    antisigma n < antisigma k := by
  let S := Finset.Icc (k-n) (k-1)
  have cardS : S.card = n := by dsimp [S]; rw [Nat.card_Icc]; omega
  have sub : S ⊆ (Finset.Icc 1 k).filter (fun j => ¬j ∣ k) := by
    intro j hj
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hj
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩, ?_⟩
    rintro ⟨c,hc⟩
    have hc2 : 2 ≤ c := by
      by_contra! h
      interval_cases c <;> simp_all <;> omega
    have := Nat.mul_le_mul_left j hc2
    omega
  have bd : n*(n+1) ≤ antisigma k := by
    unfold antisigma
    calc
      _ = ∑ _j ∈ S, (n+1) := by simp [cardS]
      _ ≤ ∑ j ∈ S, j := by
        apply Finset.sum_le_sum
        intro j hj
        have := (Finset.mem_Icc.mp hj).1
        omega
      _ ≤ _ := Finset.sum_le_sum_of_subset sub
  have less : n*n < n*(n+1) := by nlinarith
  exact (antisigma_le_sq n).trans_lt (less.trans_le bd)

theorem collision_mate_le_double {n k : ℕ} (hn : 0 < n) (same : antisigma k = antisigma n) :
    k ≤ 2*n := by
  by_contra! h
  exact (Nat.ne_of_lt (antisigma_strict_after_double hn h)) same.symm

theorem P_iff_bounded_mate (n : ℕ) :
    P n ↔ 1 ≤ n ∧ ∃ k ∈ Finset.Icc 1 (2*n), k ≠ n ∧ antisigma k = antisigma n := by
  constructor
  · rintro ⟨hn,k,hk,other,same⟩
    exact ⟨hn,k,Finset.mem_Icc.mpr ⟨hk,collision_mate_le_double (by omega) same⟩, other,same⟩
  · rintro ⟨hn,k,hk,other,same⟩
    exact ⟨hn,k,(Finset.mem_Icc.mp hk).1,other,same⟩

end OMA.S_oeis_a231364
