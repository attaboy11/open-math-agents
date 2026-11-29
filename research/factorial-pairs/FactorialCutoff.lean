import OMAStatements.S_oeis_a108068

namespace FactorialMultiplicity

/-- If a product of two factorials is smaller than B!, its first index is below B. -/
theorem index_lt_of_mul_eq {n B i j : ℕ} (hB : n < B.factorial)
    (eq : i.factorial * j.factorial = n) : i < B := by
  by_contra! bound
  have hmono := Nat.factorial_le bound
  have hproduct : i.factorial ≤ n := by
    rw [← eq]
    exact Nat.le_mul_of_pos_right _ (Nat.factorial_pos j)
  omega

/-- Evaluate A108068 on a smaller square whenever B! exceeds the target. -/
theorem count_with_cutoff (n B : ℕ) (hB : n < B.factorial) :
    OMA.S_oeis_a108068.a n =
      (((Finset.range (min (n + 1) B)) ×ˢ (Finset.range (min (n + 1) B))).filter
        (fun ij : ℕ × ℕ => ij.1.factorial * ij.2.factorial = n)).card := by
  unfold OMA.S_oeis_a108068.a
  apply congrArg Finset.card
  ext ⟨i, j⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, lt_min_iff]
  constructor
  · rintro ⟨⟨hi, hj⟩, eq⟩
    exact ⟨⟨⟨hi, index_lt_of_mul_eq hB eq⟩, hj,
      index_lt_of_mul_eq hB (show j.factorial * i.factorial = n by
        simpa only [Nat.mul_comm] using eq)⟩, eq⟩
  · rintro ⟨⟨⟨hi, _⟩, hj, _⟩, eq⟩
    exact ⟨⟨hi, hj⟩, eq⟩

end FactorialMultiplicity

#print axioms FactorialMultiplicity.count_with_cutoff
