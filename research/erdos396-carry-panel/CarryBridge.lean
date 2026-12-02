import Radix
import CarryCorrelation

/-! Connect the finite radix count to the truncated inequalities in the Erdős 396 reduction.
The equivalence between the low-digit test and the carry inequalities is from the
previously checked single-base carry-correlation proof by attaboy11's team. -/

namespace CarryPanel

private theorem digits_good (p h d c : ℕ) :
    CarryCorrelation.good p h d c = true ↔ ∀ j < d, c / p^j % p ≤ h := by
  induction d generalizing c with
  | zero => simp [CarryCorrelation.good]
  | succ d ih =>
    simp only [CarryCorrelation.good, Bool.and_eq_true, decide_eq_true_eq, ih]
    constructor
    · rintro ⟨lo, rest⟩ j hj
      cases j with
      | zero => simpa using lo
      | succ j => simpa [Nat.div_div_eq_div_mul,pow_succ'] using rest j (by omega)
    · intro all
      refine ⟨by simpa using all 0 (by omega), ?_⟩
      intro j hj
      simpa [Nat.div_div_eq_div_mul,pow_succ'] using all (j+1) (by omega)

/-- For a canonical period representative this is exactly the existence of a matching
offset for which every tested carry depth fails. -/
theorem bad_iff_no_carry {p h k d n : ℕ} (pform : p = 2*h+1) (hk : 2*k < p)
    (small : n < p^(d+1)) :
    n ∈ CarryResidues.badOffsets p h k d ↔
      ∃ i ≤ k, n % p = i ∧ ∀ j, 1 ≤ j → j ≤ d →
          2 * (((n-i)/p) % p^j) < p^j := by
  subst p
  let b := 2*h+1
  have pos : 0 < b := by dsimp [b]; omega
  have quot : (n - n%b)/b = n/b := by
    have he := Nat.mod_add_div n b
    have hs : n-n%b=b*(n/b) := by omega
    rw [hs,Nat.mul_div_cancel_left _ pos]
  dsimp [b] at quot
  rw [CarryResidues.mem_badOffsets (by omega) (by omega), ← digits_good,
    CarryCorrelation.good_iff_low_residues]
  constructor
  · rintro ⟨_,lo,tests⟩
    exact ⟨n%(2*h+1),lo,rfl,by simpa only [quot] using tests⟩
  · rintro ⟨i,hi,he,tests⟩
    subst i
    exact ⟨small,hi,by simpa only [quot] using tests⟩

end CarryPanel

#print axioms CarryPanel.bad_iff_no_carry
