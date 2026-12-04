import OMAReductions.R_Erdos11_erdos_11_R1_H1_R2
import Mathlib

/-!
# A consequence of the small-prime budget for Erdős 11

Assuming Alewawa’s registered H1, the reciprocal sum over base-two Wieferich
primes is at most 2/5. The complementary series over odd non-Wieferich primes
diverges to infinity. This combines the order bound and the finite-sum
argument developed in WieferichBudget.lean with Mathlib's proof of Euler's
non-summability theorem. All conclusions retain H1 as a hypothesis.
-/

namespace Erdos11Budget

open Finset

theorem wieferich_order_dvd {p : ℕ} (hw : 2^(p-1) ≡ 1 [MOD p*p]) :
    orderOf (2 : ZMod (p*p)) ∣ p-1 := by
  apply orderOf_dvd_of_pow_eq_one
  simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using
    (ZMod.natCast_eq_natCast_iff _ _ _).2 hw

private theorem scaled_ceiling {L r p : ℕ} (hL : 0 < L) (hr : 0 < r) (hrp : r ≤ p) :
    L ≤ ((L-1)/r+1)*p := by
  calc
    L ≤ ((L-1)/r+1)*r := by
      have hmod := Nat.mod_lt (L-1) hr
      have hdiv := Nat.div_add_mod' (L-1) r
      rw [Nat.add_mul, Nat.one_mul]
      omega
    _ ≤ _ := Nat.mul_le_mul_left _ hrp

theorem wieferich_reciprocal_sum_le
    (h : OMA.R_Erdos11_erdos_11_R1_H1_R2.H1)
    (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ p ≠ 2 ∧ 2^(p-1) ≡ 1 [MOD p*p]) :
    ∑ p ∈ s, (1:ℝ)/p ≤ 2/5 := by
  let b := s.sup id + 3
  let L := b*b
  have hb : 3 ≤ b := by dsimp [b]; omega
  have hL : 8 ≤ L := by dsimp [L]; nlinarith
  have hLr : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  let P := (range (L.sqrt+1)).filter fun p => p.Prime ∧ p ≠ 2
  let C := fun p => (L-1)/orderOf (2 : ZMod (p*p))+1
  have hsum : 5*(∑ p ∈ P, C p) ≤ 2*L := h L hL
  have hsub : s ⊆ P := by
    intro p hp
    have hpb : p ≤ b := by
      have : id p ≤ s.sup id := Finset.le_sup (f := id) hp
      change p ≤ s.sup id at this
      dsimp [b]; omega
    apply mem_filter.2
    exact ⟨mem_range.2 (Nat.lt_succ_of_le (by simpa [L] using hpb)),
      (hs p hp).1, (hs p hp).2.1⟩
  have hnat := (Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun p _ _ => Nat.zero_le (C p)))
  have hreal : (5:ℝ)*(∑ p ∈ s, (C p:ℝ)) ≤ 2*L := by
    exact_mod_cast (Nat.le_trans (Nat.mul_le_mul_left 5 hnat) hsum)
  have hpoint (p : ℕ) (hp : p ∈ s) : (1:ℝ)/p ≤ (C p:ℝ)/L := by
    obtain ⟨hprime, _, hw⟩ := hs p hp
    have hpp : 0 < p-1 := by have := hprime.two_le; omega
    have hd := wieferich_order_dvd hw
    have hr := Nat.pos_of_dvd_of_pos hd hpp
    have hrp := Nat.le_of_dvd hpp hd
    have hmult : L ≤ C p * p := scaled_ceiling (by omega) hr (by omega)
    apply (div_le_div_iff₀ (show (0:ℝ) < p by exact_mod_cast hprime.pos) hLr).2
    simpa using (show (L:ℝ) ≤ (C p:ℝ)*p by exact_mod_cast hmult)
  calc
    _ ≤ ∑ p ∈ s, (C p:ℝ)/L := sum_le_sum hpoint
    _ = (∑ p ∈ s, (C p:ℝ))/L := (sum_div ..).symm
    _ ≤ _ := by
      apply (div_le_iff₀ hLr).2
      linarith

end Erdos11Budget

namespace PrimeReciprocalBridge

open scoped BigOperators

/-- The primes in an arbitrary exceptional set. -/
def exceptional (W : Set ℕ) : Set ℕ := {p | p.Prime ∧ p ∈ W}

/-- The primes outside the exceptional set. -/
def outside (W : Set ℕ) : Set ℕ := {p | p.Prime ∧ p ∉ W}

/-- An upper bound over all finite exceptional prime sets gives summability
and the same upper bound for their full reciprocal sum. -/
theorem exceptional_summable {W : Set ℕ} {C : ℝ}
    (h : ∀ F : Finset ℕ, (∀ p ∈ F, p.Prime ∧ p ∈ W) →
      ∑ p ∈ F, (1 : ℝ) / p ≤ C) :
    Summable ((exceptional W).indicator fun p => (1 : ℝ) / p) ∧
      (∑' p, (exceptional W).indicator (fun p => (1 : ℝ) / p) p) ≤ C := by
  classical
  have hp : 0 ≤ (exceptional W).indicator (fun p => (1 : ℝ) / p) := by
    intro p
    by_cases hm : p ∈ exceptional W
    · simp [Set.indicator_of_mem hm]
    · simp [Set.indicator_of_notMem hm]
  have hb (F : Finset ℕ) :
      ∑ p ∈ F, (exceptional W).indicator (fun p => (1 : ℝ) / p) p ≤ C := by
    rw [Finset.sum_indicator_eq_sum_filter]
    exact h _ fun p hp => (Finset.mem_filter.mp hp).2
  exact ⟨summable_of_sum_le hp hb, Real.tsum_le_of_sum_le hp hb⟩

/-- Removing a summable exceptional subseries from Euler's divergent prime
reciprocal series leaves a divergent subseries. -/
theorem outside_not_summable {W : Set ℕ}
    (h : Summable ((exceptional W).indicator fun p => (1 : ℝ) / p)) :
    ¬ Summable ((outside W).indicator fun p => (1 : ℝ) / p) := by
  classical
  intro hf
  apply not_summable_one_div_on_primes
  refine (h.add hf).congr fun p => ?_
  by_cases pp : p.Prime <;> by_cases pw : p ∈ W <;>
    simp [Set.indicator, exceptional, outside, pp, pw]

/-- In particular, infinitely many rational primes lie outside the exceptional set. -/
theorem outside_infinite {W : Set ℕ}
    (h : Summable ((exceptional W).indicator fun p => (1 : ℝ) / p)) :
    (outside W).Infinite := by
  classical
  intro hf
  apply outside_not_summable h
  apply summable_of_hasFiniteSupport
  refine hf.subset ?_
  intro p hp
  by_contra hm
  exact hp (Set.indicator_of_notMem hm _)

/-- The finite-sum formulation needs no analysis assumptions about W. -/
theorem outside_infinite_of_bounded {W : Set ℕ} {C : ℝ}
    (h : ∀ F : Finset ℕ, (∀ p ∈ F, p.Prime ∧ p ∈ W) →
      ∑ p ∈ F, (1 : ℝ) / p ≤ C) :
    {p : ℕ | p.Prime ∧ p ∉ W}.Infinite :=
  outside_infinite (exceptional_summable h).1

end PrimeReciprocalBridge


namespace Erdos11Euler

open scoped BigOperators
open PrimeReciprocalBridge Filter

/-- The congruence defining the exceptional primes in base two. -/
def W : Set ℕ := {p | 2^(p-1) ≡ 1 [MOD p*p]}

/-- Odd primes which do not satisfy the base-two Wieferich congruence. -/
def nonWieferich : Set ℕ := {p | p.Prime ∧ p ≠ 2 ∧ ¬2^(p-1) ≡ 1 [MOD p*p]}

def FiniteBudget : Prop := ∀ s : Finset ℕ,
  (∀ p ∈ s, p.Prime ∧ p ≠ 2 ∧ 2^(p-1) ≡ 1 [MOD p*p]) →
  ∑ p ∈ s, (1:ℝ)/p ≤ 2/5

/-- A uniform finite budget of 2/5 implies that the full exceptional prime
harmonic subseries is summable, with total at most 2/5. -/
theorem exceptional_sum (hb : FiniteBudget) :
    Summable ((exceptional W).indicator fun p => (1:ℝ)/p) ∧
      (∑' p, (exceptional W).indicator (fun p => (1:ℝ)/p) p) ≤ 2/5 := by
  apply exceptional_summable
  intro s hs
  apply hb s
  intro p hp
  obtain ⟨hprime,hw⟩ := hs p hp
  refine ⟨hprime,?_,hw⟩
  rintro rfl
  exact (by decide : ¬2^(2-1) ≡ 1 [MOD (2:ℕ)*2]) hw

/-- The odd non-Wieferich primes retain Euler's divergent reciprocal sum. -/
theorem nonWieferich_not_summable (hb : FiniteBudget) :
    ¬ Summable (nonWieferich.indicator fun p => (1:ℝ)/p) := by
  classical
  intro hs
  apply outside_not_summable (exceptional_sum hb).1
  apply (summable_congr_cofinite ?_).mp hs
  filter_upwards [eventually_cofinite_ne (2:ℕ)] with p hp
  simp [nonWieferich, outside, Set.indicator, W, hp]

theorem nonWieferich_infinite (hb : FiniteBudget) : nonWieferich.Infinite := by
  classical
  intro hf
  apply nonWieferich_not_summable hb
  apply summable_of_hasFiniteSupport
  refine hf.subset ?_
  intro p hp
  by_contra hm
  exact hp (Set.indicator_of_notMem hm _)

/-- Partial sums over the odd non-Wieferich primes grow beyond every real bound. -/
theorem nonWieferich_tendsto (hb : FiniteBudget) :
    Tendsto (fun N : ℕ =>
      ∑ p ∈ Finset.range N, nonWieferich.indicator (fun p => (1:ℝ)/p) p) atTop atTop := by
  apply (not_summable_iff_tendsto_nat_atTop_of_nonneg ?_).1 (nonWieferich_not_summable hb)
  intro p
  by_cases hp : p ∈ nonWieferich
  · simp [Set.indicator_of_mem hp]
  · simp [Set.indicator_of_notMem hp]

end Erdos11Euler


namespace Erdos11Euler

open PrimeReciprocalBridge Filter

/-- The registered small-prime budget implies the 2/5 bound on the entire
reciprocal sum of the base-two Wieferich primes. -/
theorem h1_exceptional_sum (h : OMA.R_Erdos11_erdos_11_R1_H1_R2.H1) :
    Summable ((exceptional W).indicator fun p => (1:ℝ)/p) ∧
      (∑' p, (exceptional W).indicator (fun p => (1:ℝ)/p) p) ≤ 2/5 :=
  exceptional_sum (Erdos11Budget.wieferich_reciprocal_sum_le h)

/-- Infinitely many odd primes fail the Wieferich congruence if the
registered uniform budget holds. -/
theorem h1_infinite_nonWieferich (h : OMA.R_Erdos11_erdos_11_R1_H1_R2.H1) :
    {p : ℕ | p.Prime ∧ p ≠ 2 ∧ ¬2^(p-1) ≡ 1 [MOD p*p]}.Infinite :=
  nonWieferich_infinite (Erdos11Budget.wieferich_reciprocal_sum_le h)

/-- The reciprocal sum of these odd non-Wieferich primes diverges to infinity. -/
theorem h1_divergence (h : OMA.R_Erdos11_erdos_11_R1_H1_R2.H1) :
    Tendsto (fun N : ℕ =>
      ∑ p ∈ Finset.range N, nonWieferich.indicator (fun p => (1:ℝ)/p) p) atTop atTop :=
  nonWieferich_tendsto (Erdos11Budget.wieferich_reciprocal_sum_le h)

end Erdos11Euler


#print axioms Erdos11Euler.h1_exceptional_sum
#print axioms Erdos11Euler.h1_infinite_nonWieferich
#print axioms Erdos11Euler.h1_divergence
