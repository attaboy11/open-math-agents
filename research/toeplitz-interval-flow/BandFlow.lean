import PathCapacity
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open Finset
namespace ToeplitzPath

def value {n : ℕ} (w : Fin n → ℤ) (i : ℕ) : ℤ :=
  if hi : i < n then w ⟨i, hi⟩ else 0

def strip (n s l k : ℕ) : Finset (Fin n) :=
  univ.filter fun i => s+l ≤ i.val ∧ i.val < s+k

def bands (n e l h : ℕ) : Finset (Fin n) :=
  univ.filter fun i => (l ≤ i.val ∧ i.val ≤ h) ∨ (e+l ≤ i.val ∧ i.val ≤ e+h)

def paired {n : ℕ} (e : ℕ) (w : Fin n → ℤ) (i : ℕ) := value w i + value w (e+i)

theorem strip_sum {n s l k : ℕ} (hk : s+k ≤ n) (w : Fin n → ℤ) :
    ∑ i ∈ strip n s l k, w i = ∑ j ∈ Ico l k, value w (s+j) := by
  refine sum_bij (fun i _ => i.val-s) ?_ ?_ ?_ ?_
  · intro i hi
    have h := (mem_filter.mp hi).2
    exact mem_Ico.mpr ⟨by omega, by omega⟩
  · intro i hi j hj h
    have hi' := (mem_filter.mp hi).2
    have hj' := (mem_filter.mp hj).2
    apply Fin.ext
    omega
  · intro j hj
    obtain ⟨hlj, hjk⟩ := mem_Ico.mp hj
    have hn : s+j < n := by omega
    exact ⟨⟨s+j, hn⟩, mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩, by dsimp; omega⟩
  · intro i hi
    have h := (mem_filter.mp hi).2
    have hx : s+(i.val-s) = i.val := by omega
    simp [hx, value]

theorem band_sum {n e l h : ℕ} (hn : e+h < n) (he : h < e) (w : Fin n → ℤ) :
    ∑ i ∈ bands n e l h, w i = ∑ j ∈ Ico l (h+1), paired e w j := by
  have hsets : bands n e l h = strip n 0 l (h+1) ∪ strip n e l (h+1) := by
    ext i
    simp only [bands, strip, mem_union, mem_filter, mem_univ, true_and, Nat.zero_add]
    omega
  have hdis : Disjoint (strip n 0 l (h+1)) (strip n e l (h+1)) := by
    apply disjoint_left.mpr
    intro i hi hj
    have hl := (mem_filter.mp hi).2
    have hr := (mem_filter.mp hj).2
    omega
  rw [hsets, sum_union hdis, strip_sum (by omega), strip_sum (by omega)]
  simp [paired, sum_add_distrib]

theorem original_bands_iff_transport {n d : ℕ} (hd : n ≤ 2*d) (hn : d+1 < n)
    (a b : Fin n → ℤ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    (∀ l h, l ≤ h → h < n-(d+1) →
      ∑ i ∈ bands n (d+1) l h, a i ≤ ∑ i ∈ bands n d l (h+1), b i) ↔
    ∃ right, feasible (n-(d+1)) (paired (d+1) a) (paired d b) right := by
  have nonnegative (e) (w : Fin n → ℤ) (hw : ∀ i, 0 ≤ w i) (j) : 0 ≤ paired e w j := by
    unfold paired value
    apply add_nonneg <;> split <;> simp_all
  rw [← intervals_iff_transport _ _ _ (fun i _ => nonnegative _ _ ha i)]
  constructor
  · intro h l i hli hi
    cases i with
    | zero =>
      have : l = 0 := by omega
      subst l
      simpa using nonnegative d b hb 0
    | succ j =>
      by_cases hlj : l ≤ j
      · have hx := h l j hlj (by omega)
        rw [band_sum (by omega) (by omega), band_sum (by omega) (by omega)] at hx
        exact hx
      · have : l = j+1 := by omega
        subst l
        simpa using nonnegative d b hb (j+1)
  · intro h l j hlj hj
    rw [band_sum (by omega) (by omega), band_sum (by omega) (by omega)]
    exact h l (j+1) (by omega) (by omega)

#print axioms original_bands_iff_transport
end ToeplitzPath
