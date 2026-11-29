import OMAReductions.R_oeis_a108068_R1

/-!
At 720 the six ordered pairs are (0,6), (1,6), (6,0), (6,1), (3,5)
and (5,3). Both indices are at most six, since 7! already exceeds 720.
OEIS A108068 lists the value at index 720 in https://oeis.org/A108068/b108068.txt.
This formalizes that entry for Ciphore's reduction #91396.
-/

private theorem factorial_index_le_six {i j : ℕ}
    (h : i.factorial * j.factorial = 720) : i ≤ 6 := by
  by_contra! hlarge
  have bound := Nat.factorial_le (show 7 ≤ i by omega)
  have positive := Nat.factorial_pos j
  have upper : i.factorial ≤ 720 := by
    rw [← h]
    exact Nat.le_mul_of_pos_right _ positive
  norm_num [Nat.factorial] at bound
  omega

theorem OMA.solution : OMA.R_oeis_a108068_R1.H1 := by
  refine ⟨720, ?_⟩
  unfold OMA.S_oeis_a108068.a
  let hits (b : ℕ) := ((Finset.range b ×ˢ Finset.range b).filter
    fun p : ℕ × ℕ => p.1.factorial * p.2.factorial = 720)
  change (hits 721).card = 6
  have restrict : hits 721 = hits 7 := by
    ext ⟨i, j⟩
    simp only [hits, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    constructor
    · rintro ⟨_, h⟩
      have hi := factorial_index_le_six h
      have hj := factorial_index_le_six (show j.factorial * i.factorial = 720 by
        simpa only [Nat.mul_comm] using h)
      exact ⟨⟨by omega, by omega⟩, h⟩
    · rintro ⟨⟨hi, hj⟩, h⟩
      exact ⟨⟨by omega, by omega⟩, h⟩
  rw [restrict]
  decide +kernel
