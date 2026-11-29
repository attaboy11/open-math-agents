import Mathlib

/-! For the unidirectional four-peg puzzle, Bousch defines S_l(N) as the minimum
number of moves between perfect N-disk towers a clockwise distance l apart.
Corollary 5.6 gives S_l(N) ≥ S_l(N−2)+2S_l(N−3)+2S_l(N−4) for N≥4.
The lemma below identifies the additional constant that would suffice to prove
the conjectured adjacent-tower lower bound by induction.
Source: https://doi.org/10.36045/j.bbms.220323. -/
namespace HanoiLowerTarget

theorem defect_thirty_two (f : ℕ → ℤ)
    (initial : ∀ n < 12, f n = ([0,1,6,15,28,57,98,179,304,521,894,1519] : List ℤ).getD n 0)
    (rec : ∀ n > 11, f n = f (n-1)+f (n-2)+f (n-3)-2*f (n-5))
    (n : ℕ) (hn : 11≤n) :
    f n = f (n-2)+2*f (n-3)+2*f (n-4)+32 := by
  induction n, hn using Nat.le_induction with
  | base =>
    change f 11 = f 9+2*f 8+2*f 7+32
    rw [initial 11 (by decide),initial 9 (by decide),initial 8 (by decide),initial 7 (by decide)]
    decide
  | succ n hn ih =>
    have h := rec (n+1) (by omega)
    rw [show n+1-1=n by omega,show n+1-2=n-1 by omega,show n+1-3=n-2 by omega,
        show n+1-5=n-4 by omega] at h
    rw [show n+1-2=n-1 by omega,show n+1-3=n-2 by omega,show n+1-4=n-3 by omega]
    linarith

/-- A +32 strengthening of the four-peg lower recurrence, together with the eleven
finite lower bounds through ten disks, implies every predicted lower bound. -/
theorem lower_suffices (f d : ℕ → ℤ)
    (initial : ∀ n < 12, f n = ([0,1,6,15,28,57,98,179,304,521,894,1519] : List ℤ).getD n 0)
    (rec : ∀ n > 11, f n = f (n-1)+f (n-2)+f (n-3)-2*f (n-5))
    (small : ∀ n≤10, f n≤d n)
    (strong : ∀ n≥11, d (n-2)+2*d (n-3)+2*d (n-4)+32 ≤ d n) :
    ∀ n, f n≤d n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n≤10
    · exact small n hn
    · rw [defect_thirty_two f initial rec n (by omega)]
      have h := strong n (by omega)
      have h2 := ih (n-2) (by omega)
      have h3 := ih (n-3) (by omega)
      have h4 := ih (n-4) (by omega)
      linarith

/-- Four consecutive exact lower anchors propagate a uniform relative comparison.
Here `bousch` is the unshifted published inequality, supplied as a hypothesis.
The anchors and their common lower bound M are finite external inputs. -/
theorem relative_from_four (f d : ℕ → ℤ) (k : ℕ) (hk : 7≤k) (M : ℤ) (hm : 0≤M)
    (initial : ∀ n < 12, f n = ([0,1,6,15,28,57,98,179,304,521,894,1519] : List ℤ).getD n 0)
    (rec : ∀ n > 11, f n = f (n-1)+f (n-2)+f (n-3)-2*f (n-5))
    (bousch : ∀ n≥4, d (n-2)+2*d (n-3)+2*d (n-4) ≤ d n)
    (anchors : ∀ n, k≤n → n<k+4 → M≤f n ∧ f n≤d n) :
    ∀ n≥k, M*(f n+8)≤(M+8)*d n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    have pos : 0≤M+8 := by omega
    by_cases early : n<k+4
    · obtain ⟨a,b⟩ := anchors n hn early
      calc
        M*(f n+8) ≤ (M+8)*f n := by nlinarith only [a]
        _ ≤ (M+8)*d n := mul_le_mul_of_nonneg_left b pos
    · have recf := defect_thirty_two f initial rec n (by omega)
      have p2 := ih (n-2) (by omega) (by omega)
      have p3 := ih (n-3) (by omega) (by omega)
      have p4 := ih (n-4) (by omega) (by omega)
      calc
        M*(f n+8) = M*(f (n-2)+8)+2*(M*(f (n-3)+8))+2*(M*(f (n-4)+8)) := by
          rw [recf]; ring
        _ ≤ (M+8)*d (n-2)+2*((M+8)*d (n-3))+2*((M+8)*d (n-4)) := by linarith
        _ = (M+8)*(d (n-2)+2*d (n-3)+2*d (n-4)) := by ring
        _ ≤ (M+8)*d n := mul_le_mul_of_nonneg_left (bousch _ (by omega)) pos

private def first25 : List ℤ :=
  [0,1,6,15,28,57,98,179,304,521,894,1519,2576,4381,7434,12603,21380,36265,
   61486,104263,176808,299797,508338,861971,1461580]

private theorem check25 (f : ℕ → ℤ)
    (initial : ∀ n < 12, f n = ([0,1,6,15,28,57,98,179,304,521,894,1519] : List ℤ).getD n 0)
    (rec : ∀ n > 11, f n = f (n-1)+f (n-2)+f (n-3)-2*f (n-5)) :
    ∀ n<25, f n=first25.getD n 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases early : n<12
    · rw [initial n early]
      interval_cases n <;> decide
    · rw [rec n (by omega),ih (n-1) (by omega) (by omega),ih (n-2) (by omega) (by omega),
          ih (n-3) (by omega) (by omega),ih (n-5) (by omega) (by omega)]
      interval_cases n <;> decide

/-- The four adjacent Hanoi distances through 23 disks, checked externally, enter
as explicit finite lower-bound hypotheses. The resulting excess is bounded by
8/176808 relative to the optimal distance. -/
theorem near_optimal_from_twenty (f d : ℕ → ℤ)
    (initial : ∀ n < 12, f n = ([0,1,6,15,28,57,98,179,304,521,894,1519] : List ℤ).getD n 0)
    (rec : ∀ n > 11, f n = f (n-1)+f (n-2)+f (n-3)-2*f (n-5))
    (bousch : ∀ n≥4, d (n-2)+2*d (n-3)+2*d (n-4) ≤ d n)
    (d20 : 176808 ≤ d 20) (d21 : 299797 ≤ d 21)
    (d22 : 508338 ≤ d 22) (d23 : 861971 ≤ d 23) :
    ∀ n≥20, 176808*(f n+8)≤176816*d n := by
  apply relative_from_four f d 20 (by decide) 176808 (by decide) initial rec bousch
  intro n lo hi
  rw [check25 f initial rec n (by omega)]
  interval_cases n <;> norm_num [first25] <;> assumption

/-- The external exact distance calculation through 24 disks sharpens the
relative excess bound to 8/299797 for every disk count from 21 onward. -/
theorem near_optimal_from_twenty_one (f d : ℕ → ℤ)
    (initial : ∀ n < 12, f n = ([0,1,6,15,28,57,98,179,304,521,894,1519] : List ℤ).getD n 0)
    (rec : ∀ n > 11, f n = f (n-1)+f (n-2)+f (n-3)-2*f (n-5))
    (bousch : ∀ n≥4, d (n-2)+2*d (n-3)+2*d (n-4) ≤ d n)
    (d21 : 299797 ≤ d 21) (d22 : 508338 ≤ d 22)
    (d23 : 861971 ≤ d 23) (d24 : 1461580 ≤ d 24) :
    ∀ n≥21, 299797*(f n+8)≤299805*d n := by
  apply relative_from_four f d 21 (by decide) 299797 (by decide) initial rec bousch
  intro n lo hi
  rw [check25 f initial rec n (by omega)]
  interval_cases n <;> norm_num [first25] <;> assumption

#print axioms lower_suffices
#print axioms relative_from_four
#print axioms near_optimal_from_twenty
#print axioms near_optimal_from_twenty_one
end HanoiLowerTarget
