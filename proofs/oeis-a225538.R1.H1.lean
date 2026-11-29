import OMAReductions.R_oeis_a225538_R1

-- Proof of the bounded ordinary-seed classification for A225538.
-- Credit: @attaboy11

open OMA.S_oeis_a225538

private lemma ordinary_block (b : Fin 32) (i : Fin 125) :
    let n := 125 * b.val + i.val
    n ≤ 3983 →
    ¬(n = 1895 ∨ n = 1985 ∨ n = 2894 ∨ n = 2984 ∨ n = 3893 ∨ n = 3983) →
      ∃ m : Fin 24, 0 < m.val ∧ IsPal (step^[m.val] n) := by
  change (fun (b : Fin 32) (i : Fin 125) =>
      let n := 125 * b.val + i.val
      n ≤ 3983 →
      ¬(n = 1895 ∨ n = 1985 ∨ n = 2894 ∨ n = 2984 ∨ n = 3893 ∨ n = 3983) →
        ∃ m : Fin 24, 0 < m.val ∧
          (Nat.digits 10 (step^[m.val] n)).reverse = Nat.digits 10 (step^[m.val] n)) b i
  revert b i
  set_option maxRecDepth 100000 in
  set_option maxHeartbeats 100000000 in
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a225538_R1.H1 := by
  intro n hn hex
  have h := ordinary_block ⟨n / 125, by omega⟩ ⟨n % 125, by omega⟩
  dsimp only at h
  rw [Nat.div_add_mod] at h
  exact h hn hex
