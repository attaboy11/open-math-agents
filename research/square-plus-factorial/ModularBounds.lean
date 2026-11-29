import RegisteredCount
import FiniteCriterion
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-! Modular consequences for Robert Israel's conjecture OEIS A358074.
The count is the definition formalized by ceejcake in statement PR #18474.
The explicit cutoff uses the two-index gap estimate in FiniteCriterion. -/

namespace SquarePlusFactorial
open Finset OMA.S_oeis_a358074

/-- The finite test has exactly the conjecture's registered count and positive-index convention. -/
theorem registered_finite_criterion :
    (∀ n : ℕ, 1 ≤ n → a n ≤ 3) ↔ ∀ j : ℕ, ¬ badSecond j := exact_finite_criterion

private def pairs (n : ℕ) : Finset (ℕ × ℕ) :=
  ((range (n.sqrt + 1) ×ˢ Icc 1 n).filter fun p => p.1 ^ 2 + p.2.factorial = n)

private theorem pair_data {n x k : ℕ} (h : (x,k) ∈ pairs n) :
    1 ≤ k ∧ x^2 + k.factorial = n := by
  simp only [pairs, mem_filter, mem_product, mem_range, mem_Icc] at h
  exact ⟨h.1.2.1,h.2⟩

/-- A quadratic nonresidue modulo T! cannot use any index k ≥ T. -/
private theorem below_index {n x k T : ℕ}
    (h : ∀ y : ℕ, y^2 % T.factorial ≠ n % T.factorial)
    (he : x^2 + k.factorial = n) : k < T := by
  by_contra! hk
  have hd := Nat.factorial_dvd_factorial hk
  apply h x
  rw [← he, Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, Nat.add_zero, Nat.mod_mod]

/-- Above this explicit cutoff, non-square residues modulo T! have at most
one representation. The parameter T may be chosen separately for each n. -/
theorem at_most_one_of_nonsquare {n T : ℕ}
    (h : ∀ y : ℕ, y^2 % T.factorial ≠ n % T.factorial)
    (hsize : (T-1).factorial^2 + 4 < 4*n) : a n ≤ 1 := by
  change (pairs n).card ≤ 1
  apply card_le_one.mpr
  rintro ⟨x,i⟩ hx ⟨y,j⟩ hy
  obtain ⟨hi,he⟩ := pair_data hx
  obtain ⟨hj,hf⟩ := pair_data hy
  have bound {u v s t : ℕ} (hu : 1 ≤ u) (huv : u < v)
      (hs : s^2+u.factorial=n) (ht : t^2+v.factorial=n) : False := by
    have hv := below_index h ht
    have hb := (two_index_bounds hu huv hs ht).2
    have hf' := Nat.pow_le_pow_left (Nat.factorial_le (show v ≤ T-1 by omega)) 2
    omega
  rcases lt_trichotomy i j with hij|hij|hij
  · exact (bound hi hij he hf).elim
  · subst j
    have hp : x^2 = y^2 := by omega
    exact Prod.ext (Nat.pow_left_injective (by decide : 2 ≠ 0) hp) rfl
  · exact (bound hj hij hf he).elim

private theorem mod_four (x : ℕ) : x^2 % 4 = 0 ∨ x^2 % 4 = 1 := by
  rw [pow_two, Nat.mul_mod]
  have h := Nat.mod_lt x (by decide : 0 < 4)
  interval_cases hx : x % 4 <;> decide

/-- All natural numbers outside the square classes modulo 720 satisfy
the conjectured bound, including numbers below the cutoff in the first theorem. -/
theorem at_most_three_mod_720 {n : ℕ} (h : ∀ y : ℕ, y^2 % 720 ≠ n % 720) :
    a n ≤ 3 := by
  let K : Finset ℕ := if n % 4 < 2 then {1,4,5} else {1,2,3}
  have hkcard : K.card = 3 := by unfold K; split <;> decide
  change (pairs n).card ≤ 3
  rw [← hkcard]
  apply Finset.card_le_card_of_injOn Prod.snd
  · rintro ⟨x,k⟩ hx
    obtain ⟨hk,he⟩ := pair_data hx
    have upper := below_index (T := 6) h he
    have hmod := congrArg (· % 4) he
    rw [Nat.add_mod] at hmod
    rcases mod_four x with hs|hs <;> rw [hs] at hmod <;>
      interval_cases k <;> norm_num [Nat.factorial] at hmod <;>
      dsimp only [K] <;> rw [← hmod] <;> decide
  · rintro ⟨x,i⟩ hx ⟨y,j⟩ hy heq
    change i = j at heq
    subst j
    have he := (pair_data hx).2
    have hf := (pair_data hy).2
    have hp : x^2 = y^2 := by omega
    exact Prod.ext (Nat.pow_left_injective (by decide : 2 ≠ 0) hp) rfl

end SquarePlusFactorial

namespace SquarePlusFactorial
open Finset OMA.S_oeis_a358074

def squareClasses720 : Finset ℕ := (range 720).image (fun x => x^2 % 720)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem squareClasses720_card : squareClasses720.card = 48 := by decide +kernel

private theorem square_mem (x : ℕ) : x^2 % 720 ∈ squareClasses720 := by
  apply mem_image.mpr
  refine ⟨x % 720, mem_range.mpr (Nat.mod_lt _ (by decide)), ?_⟩
  exact (Nat.pow_mod x 2 720).symm

/-- The 672 excluded residue classes have at most three representations in all,
and at most one when n > 3601. -/
theorem outside_classes_720 {n : ℕ} (h : n % 720 ∉ squareClasses720) :
    a n ≤ 3 ∧ (3601 < n → a n ≤ 1) := by
  have hn : ∀ y : ℕ, y^2 % 720 ≠ n % 720 := by
    intro y he
    exact h (he ▸ square_mem y)
  refine ⟨at_most_three_mod_720 hn, fun hs => ?_⟩
  apply at_most_one_of_nonsquare (T := 6) hn
  change 14400 + 4 < 4*n
  omega

end SquarePlusFactorial
