import Mathlib

/-! Soundness of exact consecutive-prime block certificates. -/

namespace GilbreathPrimes

def scan (start : ℕ) : ℕ → List ℕ
  | 0 => []
  | n+1 => if start.Prime then start :: scan (start+1) n else scan (start+1) n
termination_by n => n

theorem count_scan (start span : ℕ) :
    Nat.count Nat.Prime (start+span) = Nat.count Nat.Prime start + (scan start span).length := by
  induction span generalizing start with
  | zero => simp [scan]
  | succ n ih =>
    rw [show start+(n+1) = (start+1)+n by omega, ih, Nat.count_succ]
    by_cases h : start.Prime <;> (simp [scan, h] <;> omega)

theorem nth_scan (start span i : ℕ) (hi : i < (scan start span).length) :
    Nat.nth Nat.Prime (Nat.count Nat.Prime start + i) = (scan start span)[i]! := by
  induction span generalizing start i with
  | zero => simp [scan] at hi
  | succ n ih =>
    by_cases h : start.Prime
    · cases i with
      | zero => simp [scan, h, Nat.nth_count]
      | succ j =>
        have hj : j < (scan (start+1) n).length := by simpa [scan, h] using hi
        have eq := ih (start+1) j hj
        rw [Nat.count_succ, if_pos h] at eq
        simpa [scan, h, Nat.add_assoc, Nat.add_comm 1 j] using eq
    · have hj : i < (scan (start+1) n).length := by simpa [scan, h] using hi
      have eq := ih (start+1) i hj
      simpa [scan, h, Nat.count_succ] using eq

theorem block_sound (start span rank : ℕ) (B : Array ℕ) (len : B.size = 64)
    (hg : scan start span = B.toList) (hc : Nat.count Nat.Prime start = rank) :
    Nat.count Nat.Prime (start+span) = rank+64 ∧
    ∀ i < 64, B[i]! = Nat.nth Nat.Prime (rank+i) := by
  constructor
  · simp [count_scan,hc,hg,len]
  · intro i hi
    have h := nth_scan start span i (by simpa [hg,len] using hi)
    have hh : i < B.size := len ▸ hi
    simpa [hg,hc, getElem!_pos B i hh, getElem?_pos B i hh] using h.symm

end GilbreathPrimes
