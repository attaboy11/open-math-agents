import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

/-! An optimal leaf bound for trees of recursively separated point configurations.
This is an abstract combinatorial theorem. The two children are ordered by which
one can extend a cup in the separated split; this need not be their physical order.

The corresponding extremal result for decomposable planar sets is due to
Jineon Baek and Martin Balko, “The Erdős–Szekeres Conjecture Revisited,”
SoCG 2025, Theorem 8, https://doi.org/10.4230/LIPIcs.SoCG.2025.13 .
The code proves the stated tree recurrence and its abstract attainment. -/

namespace SeparatedTree
open Finset

/-- The truncated Pascal triangle. Coordinate zero represents a one-point chain. -/
def weight (M i j : ℕ) : ℕ := if i+j ≤ M then (i+j).choose i else 0

private def row (M i B : ℕ) : ℕ := ∑ j ∈ range B, weight M i j
private def area (M A B : ℕ) : ℕ := ∑ i ∈ range A, row M i B

/-- Capacity of a rectangle of possible cup/cap depths. -/
def capacity (M A B : ℕ) : ℕ := 1 + area M A B

private theorem row_succ (M i b : ℕ) :
    row M i (b+1) = row M i b + weight M i b := sum_range_succ _ _

private theorem area_succ (M a b : ℕ) :
    area M (a+1) b = area M a b + row M a b := sum_range_succ _ _

private theorem row_mono (M i : ℕ) {b B : ℕ} (hb : b ≤ B) : row M i b ≤ row M i B :=
  sum_le_sum_of_subset_of_nonneg (range_mono hb) (by intros; omega)

theorem capacity_mono {M a A b B : ℕ} (ha : a≤A) (hb : b≤B) :
    capacity M a b ≤ capacity M A B := by
  unfold capacity area
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ i ∈ range a, row M i B := sum_le_sum fun _ _ => row_mono _ _ hb
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono ha) (by intros; omega)

private theorem uncut_row (i b : ℕ) :
    (∑ j ∈ range b, (i+j).choose i) = (i+b).choose (i+1) := by
  cases b with
  | zero => simp
  | succ b =>
    rw [show i + b.succ = b+i+1 by omega]
    exact (sum_congr rfl (fun j _ => congrArg (fun x : ℕ => x.choose i) (Nat.add_comm i j))).trans
      (Nat.sum_range_add_choose b i)

private theorem row_uncut {M i b : ℕ} (h : i+b ≤ M+1) :
    row M i b = (i+b).choose (i+1) := by
  rw [← uncut_row]
  exact sum_congr rfl fun j hj => if_pos (by have := mem_range.mp hj; omega)

private theorem area_uncut {M a b : ℕ} (h : a+b≤M) :
    capacity M a b = (a+b).choose a := by
  induction a with
  | zero => simp [capacity, area]
  | succ a ih =>
    have h₁ := ih (by omega)
    change 1+area M a b=(a+b).choose a at h₁
    change 1+area M (a+1) b=_
    rw [area_succ, ← Nat.add_assoc, h₁, row_uncut (by omega)]
    rw [Nat.succ_add, Nat.choose_succ_succ]

private theorem overlap {M a A b B : ℕ} (ha : a<A) (hb : b<B) :
    area M a B + area M A b + weight M a b ≤ area M A B + area M a b := by
  induction A, ha using Nat.le_induction with
  | base =>
    rw [area_succ, area_succ]
    have h := row_mono M a (show b+1 ≤ B by omega)
    rw [row_succ] at h
    omega
  | succ A ha ih =>
    rw [area_succ, area_succ]
    have h := row_mono M A (show b≤B by omega)
    omega

/-- The two children fit, even when their capacity rectangles overlap. The new
corner of the parent pays exactly for that overlap. -/
theorem capacity_split {M a A b B : ℕ} (ha : a<A) (hb : b<B) (h : a+b≤M) :
    capacity M a B + capacity M A b ≤ capacity M A B := by
  have he := area_uncut h
  have hc : weight M a b = (a+b).choose a := if_pos h
  have ho := overlap (M:=M) ha hb
  unfold capacity at *
  omega

private theorem row_upper (M i b : ℕ) : row M i b ≤ (M+1).choose (i+1) := by
  induction b with
  | zero => simp [row]
  | succ b ih =>
    by_cases h : i+b≤M
    · rw [row_uncut (by omega)]
      exact Nat.choose_le_choose _ (by omega)
    · simpa [row_succ, weight, h] using ih

/-- The sum on each full diagonal of the triangle is a power of two. -/
theorem capacity_le_pow (M A B : ℕ) : capacity M A B ≤ 2^(M+1) := by
  have h (N : ℕ) : ∑ i ∈ range N, (M+1).choose (i+1) ≤
      ∑ i ∈ range (M+1), (M+1).choose (i+1) := by
    induction N with
    | zero => simp
    | succ n ih =>
      by_cases hn : n < M+1
      · exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (by intros; omega)
      · simpa [sum_range_succ, Nat.choose_eq_zero_of_lt (show M+1<n+1 by omega)] using ih
  have h_all := Nat.sum_range_choose (M+1)
  rw [sum_range_succ'] at h_all
  simp only [Nat.choose_zero_right] at h_all
  have harea : area M A B ≤ ∑ i ∈ range A, (M+1).choose (i+1) :=
    sum_le_sum fun i _ => row_upper M i B
  unfold capacity
  have := h A
  omega

inductive Tree where
  | leaf
  | split (left right : Tree)
deriving Repr

namespace Tree

def leaves : Tree → ℕ
  | .leaf => 1
  | .split l r => l.leaves + r.leaves

/-- Maximum cup length minus one. -/
def cupDepth : Tree → ℕ
  | .leaf => 0
  | .split l r => max (l.cupDepth+1) r.cupDepth

/-- Maximum cap length minus one. -/
def capDepth : Tree → ℕ
  | .leaf => 0
  | .split l r => max l.capDepth (r.capDepth+1)

/-- Largest cross polygon size minus two, taking all forks of the tree. -/
def maxCross : Tree → ℕ
  | .leaf => 0
  | .split l r => max (l.cupDepth+r.capDepth) (max l.maxCross r.maxCross)

theorem leaves_le_capacity (t : Tree) (M : ℕ) (h : t.maxCross ≤ M) :
    t.leaves ≤ capacity M t.cupDepth t.capDepth := by
  induction t with
  | leaf => simp [leaves, cupDepth, capDepth, capacity, area]
  | split l r hl hr =>
    obtain ⟨hcross, hlc, hrc⟩ := (by simpa only [maxCross, max_le_iff] using h :
      l.cupDepth + r.capDepth ≤ M ∧ l.maxCross ≤ M ∧ r.maxCross ≤ M)
    simp only [leaves, cupDepth, capDepth]
    apply (Nat.add_le_add ((hl hlc).trans (capacity_mono (le_refl _) (le_max_left _ _)))
      ((hr hrc).trans (capacity_mono (le_max_right _ _) (le_refl _)))).trans
    exact capacity_split (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _))
      (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)) hcross

/-- A recursively separated tree with all cross polygons of size at most M+2
has at most 2^(M+1) leaves. -/
theorem bound (t : Tree) (M : ℕ) (h : t.maxCross ≤ M) : t.leaves ≤ 2^(M+1) :=
  (leaves_le_capacity t M h).trans (capacity_le_pow _ _ _)

end Tree

private theorem row_stable {M i b B : ℕ} (cut : M < i+b) (hb : b≤B) :
    row M i B = row M i b := by
  induction B, hb using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    rw [row_succ, ih, weight, if_neg (by omega), add_zero]

private theorem sharp_split {M a b : ℕ} (ha : a≤M) :
    capacity M a (b+1) + capacity M (a+1) (min b (M-a)) = capacity M (a+1) (b+1) := by
  let y := min b (M-a)
  have hy : a+y ≤ M := by dsimp [y]; omega
  have hrow : row M a (b+1) = row M a (y+1) := by
    by_cases hb : b≤M-a
    · simp [y,min_eq_left hb]
    · apply row_stable <;> dsimp [y] <;> omega
  have hcorner : weight M a y = (a+y).choose a := if_pos hy
  have hsmall := area_uncut hy
  change capacity M a (b+1) + capacity M (a+1) y = _
  unfold capacity at hsmall ⊢
  rw [area_succ, area_succ, hrow, row_succ, hcorner]
  omega

theorem capacity_full (M : ℕ) : capacity M (M+1) (M+1) = 2^(M+1) := by
  have h (i : ℕ) (hi : i ∈ range (M+1)) : row M i (M+1) = (M+1).choose (i+1) := by
    have hv := mem_range.mp hi
    have hrow := row_stable (M:=M) (i:=i) (b:=M+1-i) (B:=M+1) (by omega) (by omega)
    rw [hrow, row_uncut (by omega), show i+(M+1-i)=M+1 by omega]
  unfold capacity area
  rw [sum_congr rfl h]
  have he := Nat.sum_range_choose (M+1)
  rw [sum_range_succ'] at he
  simpa only [Nat.choose_zero_right, Nat.add_comm 1] using he

namespace Tree

/-- Every capacity is attained. At a fork choose its left cup bound one step
short of the whole bound, and take the largest right cap bound compatible
with both its parent and the diagonal cutoff. -/
theorem exists_optimal (M A B : ℕ) (hA : A≤M+1) (hB : B≤M+1) :
    ∃ t : Tree, t.cupDepth ≤ A ∧ t.capDepth ≤ B ∧ t.maxCross ≤ M ∧
      t.leaves = capacity M A B := by
  cases A with
  | zero => exact ⟨.leaf, by simp [cupDepth,capDepth,maxCross,leaves,capacity,area]⟩
  | succ a =>
    cases B with
    | zero => exact ⟨.leaf, by simp [cupDepth,capDepth,maxCross,leaves,capacity,area,row]⟩
    | succ b =>
      let y := min b (M-a)
      obtain ⟨l,lc,ld,lmax,lleaves⟩ := exists_optimal M a (b+1) (by omega) hB
      obtain ⟨r,rc,rd,rmax,rleaves⟩ := exists_optimal M (a+1) y hA (by dsimp [y]; omega)
      refine ⟨.split l r, ?_, ?_, ?_, ?_⟩
      · exact max_le (by omega) rc
      · exact max_le ld (by dsimp [y] at rd; omega)
      · exact max_le (by dsimp [y] at rd; omega) (max_le lmax rmax)
      · exact (congrArg₂ (· + ·) lleaves rleaves).trans (sharp_split (by omega))
termination_by A+B
decreasing_by all_goals omega

/-- For each allowable polygon size M+2 the sharp leaf count is 2^(M+1). -/
theorem sharp (M : ℕ) : ∃ t : Tree, t.maxCross ≤ M ∧ t.leaves = 2^(M+1) := by
  obtain ⟨t, _, _, hmax, ht⟩ := exists_optimal M (M+1) (M+1) (le_refl _) (le_refl _)
  exact ⟨t, hmax, ht.trans (capacity_full M)⟩

end Tree
end SeparatedTree
