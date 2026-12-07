import OMAReductions.R_mo_515645_R1_H2_R1
import ListRows

/-!
# The registered monotone surjection on consecutive ranks

The three registered fiber lemmas in the merged parent are used just as in
bdharris26's `merge_test` (PR 207043, commit 58febc1d538dd03229e867a865daeb75b12cf6ab).
The conversion back to sharp list edits uses the index-preserving converse in ListRows.
-/
namespace RegisteredCuts
open Finset
open scoped Classical

/-- Read a bounded tuple as its ordered list of block sizes. -/
def parts {n r : ℕ} (s : Fin r → Fin (n+1)) := List.ofFn (fun i => (s i).val)

/-- The actual condition inside the two support tests of the registered joins. -/
def Joined {n k : ℕ} (coarse : Fin k → Fin (n+1)) (fine : Fin (k+1) → Fin (n+1)) : Prop :=
  ∃ g : Fin (k+1) → Fin k, Monotone g ∧ Function.Surjective g ∧
    ∀ i, (coarse i).val = ∑ j ∈ univ.filter (fun j => g j = i), (fine j).val

/-- Keep the size of the list prefix that precedes the merger. -/
theorem rows_iff_lists {n k : ℕ} (coarse : Fin k → Fin (n+1)) (fine : Fin (k+1) → Fin (n+1)) :
    (∃ m : Fin k, ∀ i : Fin k, (coarse i).val = ∑ j ∈ univ.filter
      (fun j : Fin (k+1) => (if j.val ≤ m.val then j.val else j.val-1) = i.val), (fine j).val) ↔
    ∃ pre post : List ℕ, ∃ a b : ℕ,
      parts fine = pre ++ a::b::post ∧ parts coarse = pre ++ (a+b)::post := by
  have cell {r : ℕ} (s : Fin r → Fin (n+1)) (i : Fin r) :
      ((parts s)[i.val]?).getD 0 = (s i).val := by
    rw [List.getElem?_eq_getElem (by simp [parts])]
    simp [parts]
  have len {r : ℕ} (s : Fin r → Fin (n+1)) : (parts s).length = r := by simp [parts]
  constructor
  · rintro ⟨m, h⟩
    have hrow : RowsAt m (parts fine) (parts coarse) := by
      simpa only [RowsAt, cell] using h
    obtain ⟨pre,post,a,b,_,hf,hc⟩ :=
      (rowsAt_iff_lists m (parts fine) (parts coarse) (len fine) (len coarse)).mp hrow
    exact ⟨pre,post,a,b,hf,hc⟩
  · rintro ⟨pre,post,a,b,hf,hc⟩
    have hk := len coarse
    rw [hc, List.length_append, List.length_cons] at hk
    let m : Fin k := ⟨pre.length, by omega⟩
    refine ⟨m,?_⟩
    have hrow := (rowsAt_iff_lists m (parts fine) (parts coarse) (len fine) (len coarse)).mpr
      ⟨pre,post,a,b,rfl,hf,hc⟩
    simpa only [RowsAt, cell] using hrow

open OMA.R_mo_515645_R1_H2_R1 in
theorem merge_test {n k : ℕ} (t : Fin k → Fin (n+1)) (s : Fin (k+1) → Fin (n+1)) :
    (∃ g : Fin (k+1) → Fin k, Monotone g ∧ Function.Surjective g ∧
      ∀ i, (t i).val = ∑ j ∈ univ.filter (fun j => g j = i), (s j).val) ↔
    ∃ a : Fin k, ∀ i,
      (t i).val = ∑ j ∈ univ.filter (fun j : Fin (k+1) =>
        (if j.val ≤ a.val then j.val else j.val-1) = i.val), (s j).val := by
  let merge (a : Fin k) (j : Fin (k+1)) : Fin k :=
    ⟨if j.val ≤ a.val then j.val else j.val-1,by split <;> omega⟩
  have prop (a : Fin k) (j : Fin (k+1)) (i : Fin k) : merge a j = i ↔
      (if j.val ≤ a.val then j.val else j.val-1) = i.val := Fin.ext_iff
  constructor
  · rintro ⟨g,gm,gs,e⟩
    obtain ⟨a,ha,hrest⟩ := adjacent_rank_surjection_fibers g gs
    have ge : g = merge a := monotone_succ_rank_merge_unique gm
      (standard_merge_monotone a) a ha (standard_merge_double_card a)
      hrest (fun b hb => standard_merge_single_fiber a b hb)
    refine ⟨a,?_⟩
    subst g
    simpa only [prop] using e
  · rintro ⟨a,e⟩
    exact ⟨merge a, standard_merge_monotone a, standard_merge_surjective a,
      by simpa only [prop] using e⟩

theorem joined_iff_lists {n k : ℕ} (coarse : Fin k → Fin (n+1)) (fine : Fin (k+1) → Fin (n+1)) :
    Joined coarse fine ↔ ∃ pre post : List ℕ, ∃ a b : ℕ,
      parts fine = pre ++ a::b::post ∧ parts coarse = pre ++ (a+b)::post :=
  (merge_test coarse fine).trans (rows_iff_lists coarse fine)

end RegisteredCuts
