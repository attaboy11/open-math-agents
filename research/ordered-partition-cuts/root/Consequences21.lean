import Mathlib.Tactic
import Check21

namespace Check21

/-- A checked subtree certifies each of the consecutively indexed sectors in it. -/
theorem sector_of_tree (d g j : ℕ) (hj : j < 2^d)
    (h : sectorTree d g = true) : auditSector (g * 2^d + j) = true := by
  induction d generalizing g j with
  | zero =>
    have hj' : j = 0 := by simpa using hj
    simpa [hj', sectorTree] using h
  | succ d ih =>
    have ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h
    by_cases hlt : j < 2^d
    · have H := ih (2*g) j hlt hl
      convert H using 1 <;> rw [pow_succ] <;> ring
    · have hle : 2^d ≤ j := by omega
      let t := j-2^d
      have ht : t < 2^d := by dsimp [t]; rw [pow_succ] at hj; omega
      have H := ih (2*g+1) t ht hr
      have hjt : j=t+2^d := by dsimp [t]; omega
      calc
        auditSector (g*2^(d+1)+j) = auditSector ((2*g+1)*2^d+t) := by
          congr 1
          nth_rw 1 [hjt]
          rw [pow_succ]
          ring
        _ = true := H

private theorem fold_checked {α : Type} (l : List α) (p : α → Bool)
    (inc : α → ℕ) (ok : Bool) (s : ℕ)
    (h : (l.foldl (fun a x => (a.1 && p x, a.2 + inc x)) (ok,s)).1 = true) :
    ok = true ∧ ∀ x ∈ l, p x = true := by
  induction l generalizing ok s with
  | nil => exact ⟨h, by simp⟩
  | cons x xs ih =>
    rcases ih (ok && p x) (s+inc x) h with ⟨hp,hxs⟩
    rcases Bool.and_eq_true_iff.mp hp with ⟨hok,hx⟩
    exact ⟨hok, by simpa [hx] using hxs⟩

theorem row_of_sector (g l : ℕ) (h : auditSector g = true)
    (hl : l ∈ (lowSeven[15-popDirect 13 g]?).getD []) :
    checkRow (128*g+l) = true := by
  simp only [auditSector, Bool.and_eq_true_iff] at h
  exact (fold_checked _ (fun j => checkRow (128*g+j)) (fun j => row (128*g+j)%2048)
    true 0 h.1.1.1).2 l hl

theorem col_of_sector (g l : ℕ) (h : auditSector g = true)
    (hl : l ∈ (lowSeven[14-popDirect 13 g]?).getD []) :
    0 < checkedCap (128*g+l) := by
  simp only [auditSector, Bool.and_eq_true_iff] at h
  have H := (fold_checked _ (fun j => decide (0<checkedCap (128*g+j)))
    (fun j => checkedCap (128*g+j)-1) true 0 h.1.1.2).2 l hl
  simpa using H

end Check21
