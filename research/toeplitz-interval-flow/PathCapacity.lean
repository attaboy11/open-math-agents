import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Int.Order.Basic
import Lean.Elab.Tactic.Omega

open Finset

namespace ToeplitzPath

/-- The amount that must pass from the previous edge into vertex i under leftmost-first filling. -/
def spill (a b : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | i + 1 => max 0 (spill a b i + a i - b i)

def prefixSum (a : ℕ → ℤ) (i : ℕ) : ℤ := ∑ j ∈ range i, a j

@[simp] theorem prefix_succ (a : ℕ → ℤ) (i : ℕ) : prefixSum a (i+1) = prefixSum a i + a i :=
  sum_range_succ _ _

theorem spill_nonneg (a b : ℕ → ℤ) (i : ℕ) : 0 ≤ spill a b i := by
  cases i with
  | zero => rfl
  | succ i => exact le_max_left _ _

theorem prefix_deficit_le (a b : ℕ → ℤ) {l i : ℕ} (hl : l ≤ i) :
    prefixSum a i - prefixSum a l - (prefixSum b i - prefixSum b l) ≤ spill a b i := by
  induction i with
  | zero =>
    have : l = 0 := by omega
    subst l
    simp [spill]
  | succ i ih =>
    by_cases h : l ≤ i
    · have := ih h
      have hm := le_max_right 0 (spill a b i + a i - b i)
      simp only [prefix_succ, spill]
      omega
    · have : l = i+1 := by omega
      subst l
      simpa using spill_nonneg a b (i+1)

theorem attained_deficit (a b : ℕ → ℤ) (i : ℕ) : ∃ l ≤ i,
    spill a b i = prefixSum a i - prefixSum a l - (prefixSum b i - prefixSum b l) := by
  induction i with
  | zero => exact ⟨0, by omega, by simp [spill]⟩
  | succ i ih =>
    obtain ⟨l, hl, h⟩ := ih
    by_cases hp : 0 ≤ spill a b i + a i - b i
    · refine ⟨l, by omega, ?_⟩
      rw [spill, max_eq_right hp, prefix_succ, prefix_succ, h]
      omega
    · refine ⟨i+1, by omega, ?_⟩
      simp [spill, max_eq_left (by omega : spill a b i + a i - b i ≤ 0)]

/-- For a group of consecutive far-band positions [l,i), the adjacent near-band positions are [l,i]. -/
def intervalCapacity (N : ℕ) (a b : ℕ → ℤ) : Prop :=
  ∀ l i, l ≤ i → i ≤ N → (∑ j ∈ Ico l i, a j) ≤ ∑ j ∈ Ico l (i+1), b j

theorem intervals_iff_spill (N : ℕ) (a b : ℕ → ℤ) :
    intervalCapacity N a b ↔ ∀ i ≤ N, spill a b i ≤ b i := by
  constructor
  · intro h i hi
    obtain ⟨l, hl, hx⟩ := attained_deficit a b i
    have hc := h l i hl hi
    rw [sum_Ico_eq_sub _ hl, sum_Ico_eq_sub _ (show l ≤ i+1 by omega)] at hc
    change prefixSum a i - prefixSum a l ≤ prefixSum b (i+1) - prefixSum b l at hc
    rw [prefix_succ] at hc
    omega
  · intro h l i hl hi
    have hx := prefix_deficit_le a b hl
    have hb := h i hi
    rw [sum_Ico_eq_sub _ hl, sum_Ico_eq_sub _ (show l ≤ i+1 by omega)]
    change prefixSum a i - prefixSum a l ≤ prefixSum b (i+1) - prefixSum b l
    rw [prefix_succ]
    omega

/-- At edge i send right(i+1) units right and a(i)-right(i+1) left. The other inflow
at vertex i is right(i); the terminal vertex has no outgoing edge demand. -/
def feasible (N : ℕ) (a b right : ℕ → ℤ) : Prop :=
  right 0 = 0 ∧
  (∀ i < N, 0 ≤ right (i+1) ∧ right (i+1) ≤ a i ∧
    right i + (a i - right (i+1)) ≤ b i) ∧ right N ≤ b N

theorem greedy_feasible (N : ℕ) (a b : ℕ → ℤ) (ha : ∀ i < N, 0 ≤ a i)
    (h : ∀ i ≤ N, spill a b i ≤ b i) : feasible N a b (spill a b) := by
  refine ⟨rfl, ?_, h _ (le_refl _)⟩
  intro i hi
  have h₁ := ha i hi
  have h₂ := h i (Nat.le_of_lt hi)
  have h₃ := le_max_right 0 (spill a b i + a i - b i)
  refine ⟨spill_nonneg a b _, ?_, ?_⟩
  · change max _ _ ≤ _
    apply max_le h₁
    omega
  · change spill a b i + (a i - max 0 (spill a b i + a i - b i)) ≤ b i
    omega

theorem spill_minimal (N : ℕ) (a b right : ℕ → ℤ) (h : feasible N a b right)
    {i : ℕ} (hi : i ≤ N) : spill a b i ≤ right i := by
  induction i with
  | zero => simp [spill, h.1]
  | succ i ih =>
    have h' := ih (by omega)
    obtain ⟨hn, _, hc⟩ := h.2.1 i (by omega)
    change max 0 (spill a b i + a i - b i) ≤ right (i+1)
    apply max_le hn
    omega

theorem intervals_iff_transport (N : ℕ) (a b : ℕ → ℤ) (ha : ∀ i < N, 0 ≤ a i) :
    intervalCapacity N a b ↔ ∃ right, feasible N a b right := by
  rw [intervals_iff_spill]
  constructor
  · intro h
    exact ⟨spill a b, greedy_feasible N a b ha h⟩
  · rintro ⟨right, h⟩ i hi
    apply (spill_minimal N a b right h hi).trans
    by_cases ht : i = N
    · subst i
      exact h.2.2
    · obtain ⟨_, hn, hc⟩ := h.2.1 i (by omega)
      omega

#print axioms intervals_iff_transport
#print axioms spill_minimal
end ToeplitzPath
