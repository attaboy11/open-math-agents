import CRTProduct
import CarryBridge

/-! Finite-prime correlations on the progression in the Erdős 396 reduction.
The bound d tests the first d carry depths of a single cofactor. -/

namespace CarryPanel

open Finset CarryResidues CarryDensityCRT

/-- Failure of every doubling carry through depth d at one of the matching offsets. -/
def fails (p k d n : ℕ) : Prop :=
  ∃ i ≤ k, n % p = i ∧ ∀ j, 1 ≤ j → j ≤ d → 2 * (((n-i)/p) % p^j) < p^j

private theorem failure_by_quotient {p k d n : ℕ} (hp : 0 < p) :
    fails p k d n ↔ n%p ≤ k ∧ ∀ j, 1 ≤ j → j ≤ d → 2*((n/p)%p^j) < p^j := by
  have h := Nat.mod_add_div n p
  have hq : (n - n%p)/p = n/p := by
    rw [show n-n%p=p*(n/p) by omega, Nat.mul_div_cancel_left _ hp]
  constructor
  · rintro ⟨i,hi,he,t⟩
    subst i
    exact ⟨hi,by simpa only [hq] using t⟩
  · rintro ⟨hi,t⟩
    exact ⟨_,hi,rfl,by simpa only [hq] using t⟩

theorem failure_period {p k d n : ℕ} (hp : 0 < p) :
    fails p k d (n % p^(d+1)) ↔ fails p k d n := by
  rw [failure_by_quotient hp, failure_by_quotient hp]
  have hl : n % p^(d+1) % p = n%p := Nat.mod_mod_of_dvd _ (dvd_pow_self _ (by omega))
  have hq : n % p^(d+1) / p = n/p % p^d := by
    rw [pow_succ', Nat.mod_mul_right_div_self]
  rw [hl,hq]
  apply and_congr_right
  intro _
  constructor <;> intro hall j hj hd <;> specialize hall j hj hd <;>
    simpa only [Nat.mod_mod_of_dvd _ (pow_dvd_pow p hd)] using hall

/-- Good residue classes in one prime-power period, expressed as natural representatives. -/
def goodResidues (p h k d : ℕ) : Finset ℕ := range (p^(d+1)) \ badOffsets p h k d

theorem good_period {p h k d n : ℕ} (form : p = 2*h+1) (hk : 2*k < p) :
    n%p^(d+1) ∈ goodResidues p h k d ↔ ¬ fails p k d n := by
  have hp : 0 < p := by omega
  have hr := Nat.mod_lt n (pow_pos hp (d+1))
  simp only [goodResidues, mem_sdiff, mem_range, hr, true_and]
  change (¬ _ ∈ _) ↔ _
  rw [bad_iff_no_carry form hk hr]
  exact not_congr (failure_period hp)

theorem good_card {p h k d : ℕ} (hh : h < p) (hk : k < p) :
    (goodResidues p h k d).card = p^(d+1) - (k+1)*(h+1)^d := by
  have sub : badOffsets p h k d ⊆ range (p^(d+1)) := by
    intro a ha
    exact mem_range.mpr ((mem_badOffsets hh hk).mp ha).1
  simp only [goodResidues, card_sdiff_of_subset sub, card_range, badOffsets_card p h k d hh hk]

/-- Exact two-prime good count, including arbitrary offsets up to k and all requested depths. -/
theorem two_base_good {p q h g k d e M : ℕ}
    [NeZero (p^(d+1))] [NeZero (q^(e+1))]
    (pform : p=2*h+1) (qform : q=2*g+1) (kp : 2*k < p) (kq : 2*k < q)
    (cop : (p^(d+1)).Coprime (q^(e+1)))
    (hm : M.Coprime (p^(d+1)*q^(e+1))) (hmpos : 0 < M) :
    ((range (p^(d+1)*q^(e+1))).filter (fun t =>
       (M*(t+1)-1)%p^(d+1) ∈ goodResidues p h k d ∧
       (M*(t+1)-1)%q^(e+1) ∈ goodResidues q g k e)).card =
    (p^(d+1)-(k+1)*(h+1)^d) * (q^(e+1)-(k+1)*(g+1)^e) := by
  have shift (t : ℕ) : M*(t+1)-1 = M*t+(M-1) := by rw [Nat.mul_add, Nat.mul_one]; omega
  have key := card_affine_range cop M (M-1) hm (goodResidues p h k d) (goodResidues q g k e)
    (by exact sdiff_subset) (by exact sdiff_subset)
  simpa only [shift, good_card (show h<p by omega) (show k<p by omega),
    good_card (show g<q by omega) (show k<q by omega)] using key

/-- Starts satisfying the actual pair of depth-bounded carry tests on the progression. -/
noncomputable def goodStarts (p q k d e M : ℕ) : Finset ℕ := by
  classical
  exact (range (p^(d+1)*q^(e+1))).filter (fun t =>
    ¬ fails p k d (M*(t+1)-1) ∧ ¬ fails q k e (M*(t+1)-1))

theorem goodStarts_card {p q h g k d e M : ℕ}
    [NeZero (p^(d+1))] [NeZero (q^(e+1))]
    (pform : p=2*h+1) (qform : q=2*g+1) (kp : 2*k < p) (kq : 2*k < q)
    (cop : (p^(d+1)).Coprime (q^(e+1)))
    (hm : M.Coprime (p^(d+1)*q^(e+1))) (hmpos : 0 < M) :
    (goodStarts p q k d e M).card =
    (p^(d+1)-(k+1)*(h+1)^d) * (q^(e+1)-(k+1)*(g+1)^e) := by
  classical
  unfold goodStarts
  simpa only [good_period pform kp, good_period qform kq] using
    two_base_good pform qform kp kq cop hm hmpos

end CarryPanel

#print axioms CarryPanel.goodStarts_card
