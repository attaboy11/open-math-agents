import Std

namespace CofactorBands

/-- The cofactor never produces a carry in the lowest j digits, at any positive depth. -/
def Fails (p c : Nat) : Prop := ∀ j : Nat, 1 ≤ j → 2 * (c % p^j) < p^j

/-- Above the cube-root cutoff for the original integer p*c, two tests suffice. -/
theorem two_tests {p c : Nat} (hp : 2 ≤ p) (hc : c < p^2) :
    Fails p c ↔ 2*(c%p)<p ∧ 2*c<p^2 := by
  constructor
  · intro h
    exact ⟨by simpa using h 1 (by decide), by simpa [Nat.mod_eq_of_lt hc] using h 2 (by decide)⟩
  · rintro ⟨first,second⟩ j hj
    by_cases h1 : j=1
    · simpa [h1] using first
    · have grow : p^2 ≤ p^j := Nat.pow_le_pow_right (by omega) (by omega)
      have bound := Nat.mul_le_mul_left 2 (Nat.mod_le c (p^j))
      omega

/-- Fixing the upper cofactor digit turns the two tests into an interval of possible divisors. -/
theorem interval_iff {p c a : Nat} (hp : 2 ≤ p) :
    (c / p = a ∧ c < p^2 ∧ Fails p c) ↔
    (2*a+1 ≤ p ∧ 2*c < (2*a+1)*p ∧ a*p ≤ c) := by
  constructor
  · rintro ⟨rfl,hc,fail⟩
    obtain ⟨low,high⟩ := (two_tests hp hc).1 fail
    have qle := Nat.div_mul_le_self c p
    have lo := Nat.mod_add_div c p
    have le : 2*(c/p) < p := by
      apply Nat.lt_of_mul_lt_mul_right (a := p)
      calc
        (2*(c/p))*p ≤ 2*c := by simpa [Nat.mul_assoc] using Nat.mul_le_mul_left 2 qle
        _ < p*p := by simpa [Nat.pow_two] using high
    refine ⟨by omega, ?_, qle⟩
    rw [Nat.add_mul, Nat.one_mul]
    have identity : 2*c = 2*(c%p)+(2*(c/p))*p := by
      rw [Nat.mul_assoc, Nat.mul_comm (c/p) p, ← Nat.mul_add, lo]
    omega
  · rintro ⟨size,upper,lower⟩
    have ppos : 0 < p := by omega
    have top : c < (a+1)*p := by
      rw [Nat.add_mul, Nat.one_mul] at upper ⊢
      rw [Nat.mul_assoc] at upper
      omega
    have q : c / p = a := Nat.le_antisymm
      (by have := (Nat.div_lt_iff_lt_mul ppos).2 top; omega)
      ((Nat.le_div_iff_mul_le ppos).2 lower)
    have high : 2*c < p^2 := by
      have := Nat.mul_le_mul_right p size
      rw [Nat.pow_two]
      omega
    have hc : c < p^2 := by omega
    refine ⟨q,hc,(two_tests hp hc).2 ⟨?_,high⟩⟩
    have lo := Nat.mod_add_div c p
    rw [q,Nat.mul_comm p a] at lo
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc] at upper
    omega

/-- An upper digit can belong to only one of the intervals, including endpoints. -/
theorem unique_band {p c a b : Nat} (hp : 2 ≤ p)
    (ha : 2*a+1 ≤ p ∧ 2*c < (2*a+1)*p ∧ a*p ≤ c)
    (hb : 2*b+1 ≤ p ∧ 2*c < (2*b+1)*p ∧ b*p ≤ c) : a=b :=
  ((interval_iff hp).2 ha).1.symm.trans ((interval_iff hp).2 hb).1

/-- Failure of the exact project carry test in the cubic sector. The preceding
residue test in the target selects positions with `n % p = i`. -/
theorem mask_failure_iff_band {n i p : Nat} (hp : 2 ≤ p) (cubic : n-i < p^3) :
    (¬ (p ≤ 2*i ∨ ∃ j : Nat, 1 ≤ j ∧ p^j ≤ 2*(((n-i)/p)%p^j))) ↔
      2*i < p ∧ ∃ a : Nat, 2*a+1 ≤ p ∧ 2*((n-i)/p) < (2*a+1)*p ∧ a*p ≤ (n-i)/p := by
  have small : (n-i)/p < p^2 := (Nat.div_lt_iff_lt_mul (by omega)).2 (by
    simpa [Nat.pow_succ] using cubic)
  constructor
  · intro h
    have f : Fails p ((n-i)/p) := by
      intro j hj
      exact Nat.lt_of_not_ge (fun hle => h (Or.inr ⟨j,hj,hle⟩))
    exact ⟨Nat.lt_of_not_ge (fun hle => h (Or.inl hle)), _, (interval_iff hp).1 ⟨rfl,small,f⟩⟩
  · rintro ⟨above,a,band⟩ (near | ⟨j,pos,carry⟩)
    · omega
    · have fails := ((interval_iff hp).2 band).2.2 j pos
      omega

#print axioms mask_failure_iff_band
#print axioms interval_iff
#print axioms unique_band
end CofactorBands
