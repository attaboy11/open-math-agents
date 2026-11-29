import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Choose.Basic

namespace HighCarryDensity

open Finset

/-- A positive integer has at most two distinct prime factors whose cubes exceed it. -/
theorem cubicPrimeCard (y : ℕ) (hy : 0 < y) (P : Finset ℕ)
    (marked : ∀ p ∈ P, p.Prime ∧ p ∣ y ∧ y < p^3) : P.card ≤ 2 := by
  apply Nat.le_of_not_gt
  intro crowded
  obtain ⟨a, ha, b, hb, c, hc, ab, ac, bc⟩ := Finset.two_lt_card.mp crowded
  obtain ⟨pa, da, aboveA⟩ := marked a ha
  obtain ⟨pb, db, aboveB⟩ := marked b hb
  obtain ⟨pc, dc, aboveC⟩ := marked c hc
  have dab := Nat.Prime.dvd_mul_of_dvd_ne ab pa pb da db
  have cop : c.Coprime (a*b) :=
    ((Nat.coprime_primes pc pa).mpr (Ne.symm ac)).mul_right
      ((Nat.coprime_primes pc pb).mpr (Ne.symm bc))
  have productBound := Nat.le_of_dvd hy (cop.mul_dvd_of_dvd_of_dvd dc dab)
  let m := min c (min a b)
  have smallA : m ≤ a := by dsimp [m]; omega
  have smallB : m ≤ b := by dsimp [m]; omega
  have smallC : m ≤ c := by dsimp [m]; omega
  have chosen : m = a ∨ m = b ∨ m = c := by dsimp [m]; omega
  have above : y < m^3 := by rcases chosen with h | h | h <;> rwa [h]
  have cubeBound : m^3 ≤ c*(a*b) := by
    have := Nat.mul_le_mul smallC (Nat.mul_le_mul smallA smallB)
    simpa only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc] using this
  omega

private theorem hits_add_pairs (n : ℕ) (small : n ≤ 2) :
    (if 0 < n then 1 else 0) + n.choose 2 = n := by
  have cases : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  rcases cases with rfl | rfl | rfl <;> decide

/-- Exact second-order inclusion-exclusion, valid whenever each point has at most two marks. -/
theorem union_add_pairs_eq_incidences (S : Finset ℕ) (w : ℕ → ℕ)
    (atMostTwo : ∀ t ∈ S, w t ≤ 2) :
    (S.filter (fun t => 0 < w t)).card + ∑ t ∈ S, (w t).choose 2 = ∑ t ∈ S, w t := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert t S hnew ih =>
    have localCount := hits_add_pairs (w t) (atMostTwo t (mem_insert_self _ _))
    have rest := ih (fun s hs => atMostTwo s (mem_insert_of_mem hs))
    by_cases pos : 0 < w t
    · have fresh : t ∉ S.filter (fun s => 0 < w s) := fun h => hnew (mem_filter.mp h).1
      simp only [Finset.filter_insert, if_pos pos, card_insert_of_notMem fresh,
        sum_insert hnew] at *
      omega
    · simp only [Finset.filter_insert, if_neg pos, sum_insert hnew] at *
      omega

/-- For a single offset, the failed positions are the total prime incidences minus
the number of unordered pairs of marked primes at the same position. -/
theorem cubicFailureCount (S : Finset ℕ) (y : ℕ → ℕ) (marks : ℕ → Finset ℕ)
    (positive : ∀ t ∈ S, 0 < y t)
    (marked : ∀ t ∈ S, ∀ p ∈ marks t, p.Prime ∧ p ∣ y t ∧ y t < p^3) :
    (S.filter (fun t => 0 < (marks t).card)).card =
      (∑ t ∈ S, (marks t).card) - (∑ t ∈ S, (marks t).card.choose 2) := by
  have equation := union_add_pairs_eq_incidences S (fun t => (marks t).card)
    (fun t ht => cubicPrimeCard (y t) (positive t ht) (marks t) (marked t ht))
  omega

/-- Reverse a count from marked positions to the fibers of each mark. -/
private theorem countByMark {α : Type} [DecidableEq α] (S : Finset ℕ)
    (P : Finset α) (marks : ℕ → Finset α) (covered : ∀ t ∈ S, marks t ⊆ P) :
    (∑ t ∈ S, (marks t).card) = ∑ p ∈ P, (S.filter (fun t => p ∈ marks t)).card := by
  calc
    _ = ∑ t ∈ S, ∑ p ∈ P, if p ∈ marks t then 1 else 0 := by
      apply sum_congr rfl
      intro t ht
      rw [← card_filter, filter_mem_eq_inter, inter_eq_right.mpr (covered t ht)]
    _ = _ := by rw [sum_comm]; simp only [card_filter]

/-- Exact sieve in terms of prime fibers and intersections for two distinct primes.
`P.powersetCard 2` indexes each unordered pair once. -/
theorem cubicPrimeFiberSieve (S P : Finset ℕ) (y : ℕ → ℕ) (marks : ℕ → Finset ℕ)
    (positive : ∀ t ∈ S, 0 < y t) (covered : ∀ t ∈ S, marks t ⊆ P)
    (marked : ∀ t ∈ S, ∀ p ∈ marks t, p.Prime ∧ p ∣ y t ∧ y t < p^3) :
    (S.filter (fun t => 0 < (marks t).card)).card =
      (∑ p ∈ P, (S.filter (fun t => p ∈ marks t)).card) -
      (∑ pair ∈ P.powersetCard 2, (S.filter (fun t => pair ⊆ marks t)).card) := by
  rw [cubicFailureCount S y marks positive marked, countByMark S P marks covered]
  congr 1
  simp_rw [← card_powersetCard]
  rw [countByMark S (P.powersetCard 2) (fun t => (marks t).powersetCard 2)
    (fun t ht => powersetCard_mono (covered t ht))]
  apply sum_congr rfl
  intro pair hp
  have two := (mem_powersetCard.mp hp).2
  simp only [mem_powersetCard, two, and_true]

end HighCarryDensity
