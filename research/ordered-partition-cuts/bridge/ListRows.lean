import Mathlib

/-!
# A single adjacent merger in finite tuple coordinates

The forward evaluation of the three index ranges follows `merge_list_rows`
by @bdharris26, PR 207043, commit 58febc1d538dd03229e867a865daeb75b12cf6ab.
The converse constructs the two blocks at the specified index and identifies
the resulting coarse list entry by entry.
-/

namespace RegisteredCuts
open Finset

/-- The row sums for the order-preserving merger at the index `m`. -/
def RowsAt {k : ℕ} (m : Fin k) (fine coarse : List ℕ) : Prop :=
  ∀ i : Fin k, coarse[i.val]?.getD 0 =
    ∑ j ∈ univ.filter (fun j : Fin (k+1) =>
      (if j.val ≤ m.val then j.val else j.val-1) = i.val), fine[j.val]?.getD 0

private theorem rows_of_lists {k : ℕ} (m : Fin k) (pre post : List ℕ) (a b : ℕ)
    (hm : m.val = pre.length) :
    RowsAt m (pre ++ a::b::post) (pre ++ (a+b)::post) := by
  classical
  intro i
  rcases lt_trichotomy i.val pre.length with low | mid | high
  · have cut : (univ.filter (fun j : Fin (k+1) =>
        (if j.val ≤ m.val then j.val else j.val-1) = i.val)) = {i.castSucc} := by
      ext j
      simp only [mem_filter,mem_univ,true_and,mem_singleton,Fin.ext_iff,Fin.val_castSucc]
      rw [hm]
      split <;> omega
    rw [cut,sum_singleton]
    simp [List.getElem?_append,low]
  · have cut : (univ.filter (fun j : Fin (k+1) =>
        (if j.val ≤ m.val then j.val else j.val-1) = i.val)) = {i.castSucc,i.succ} := by
      ext j
      simp only [mem_filter,mem_univ,true_and,mem_insert,mem_singleton,Fin.ext_iff,
        Fin.val_castSucc,Fin.val_succ]
      rw [hm]
      split <;> omega
    have ne : i.castSucc ≠ i.succ := by intro e; have := congrArg Fin.val e; simp at this
    rw [cut,sum_pair ne]
    simp [mid]
  · have cut : (univ.filter (fun j : Fin (k+1) =>
        (if j.val ≤ m.val then j.val else j.val-1) = i.val)) = {i.succ} := by
      ext j
      simp only [mem_filter,mem_univ,true_and,mem_singleton,Fin.ext_iff,Fin.val_succ]
      rw [hm]
      split <;> omega
    rw [cut,sum_singleton]
    obtain ⟨d,hd⟩ : ∃ d, i.val=pre.length+d+1 := ⟨i.val-pre.length-1,by omega⟩
    simp [Fin.val_succ,hd,List.getElem?_append, show ¬ pre.length+d+1 < pre.length by omega,
      show ¬ pre.length+d+1+1 < pre.length by omega,
      show pre.length+d+1-pre.length=d+1 by omega,
      show pre.length+d+1+1-pre.length=d+1+1 by omega]

private theorem split_two (L : List ℕ) (m : ℕ) (h : m+1 < L.length) :
    ∃ pre post : List ℕ, ∃ a b : ℕ, pre.length = m ∧ L = pre ++ a::b::post := by
  induction m generalizing L with
  | zero =>
    cases L with
    | nil => simp at h
    | cons a L =>
      cases L with
      | nil => simp at h
      | cons b post => exact ⟨[], post, a, b, rfl, rfl⟩
  | succ m ih =>
    cases L with
    | nil => simp at h
    | cons c L =>
      obtain ⟨pre, post, a, b, hp, rfl⟩ := ih L (by simpa using h)
      exact ⟨c::pre, post, a, b, by simp [hp], rfl⟩

theorem rowsAt_iff_lists {k : ℕ} (m : Fin k) (fine coarse : List ℕ)
    (hf : fine.length = k + 1) (hc : coarse.length = k) :
    RowsAt m fine coarse ↔ ∃ pre post : List ℕ, ∃ a b : ℕ,
      pre.length = m.val ∧ fine = pre ++ a::b::post ∧ coarse = pre ++ (a+b)::post := by
  constructor
  · intro hrow
    obtain ⟨pre,post,a,b,hp,h⟩ := split_two fine m.val (by omega)
    refine ⟨pre,post,a,b,hp,h,?_⟩
    subst fine
    have hnew := rows_of_lists m pre post a b hp.symm
    have hs : coarse.length = (pre ++ (a+b)::post).length := by
      simp only [List.length_append, List.length_cons] at hf ⊢
      omega
    apply List.ext_getElem hs
    intro i hi hj
    let j : Fin k := ⟨i,by omega⟩
    have eq := (hrow j).trans (hnew j).symm
    change (coarse[i]?).getD 0 = ((pre ++ (a+b)::post)[i]?).getD 0 at eq
    simpa only [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, Option.getD_some] using eq
  · rintro ⟨pre,post,a,b,hp,rfl,rfl⟩
    exact rows_of_lists m pre post a b hp.symm

end RegisteredCuts
