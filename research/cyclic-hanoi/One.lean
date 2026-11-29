import OMAStatements.S_oeis_a338089
import OMAStatements.S_oeis_a338024

/-! The one-peg-away OEIS statement encodes paths as finite time-indexed functions.
Its legal moves are definitionally equal to the three-peg-away statement's moves. -/
namespace HanoiCert
open OMA.S_oeis_a338089

def Timed {n : ℕ} (k : ℕ) (s t : Fin n → Fin 4) : Prop :=
  ∃ f : Fin (k+1) → (Fin n → Fin 4),
    f 0 = s ∧ f (Fin.last k) = t ∧ ∀ i : Fin k, Step (f i.castSucc) (f i.succ)

theorem reach_iff_timed {n k : ℕ} {s t : Fin n → Fin 4} : Reach k s t ↔ Timed k s t := by
  induction k generalizing s with
  | zero =>
    constructor
    · intro eq
      exact ⟨fun _ => s,rfl,eq,Fin.elim0⟩
    · rintro ⟨f,h0,hl,_⟩
      exact h0.symm.trans hl
  | succ k ih =>
    constructor
    · rintro ⟨u,hu,ht⟩
      obtain ⟨f,f0,fl,fs⟩ := ih.mp ht
      refine ⟨Fin.cons s f,by simp,by simpa [←Fin.succ_last] using fl,?_⟩
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa [f0] using hu
      · simpa [←Fin.succ_castSucc] using fs j
    · rintro ⟨f,f0,fl,fs⟩
      refine ⟨f 1,?_,ih.mpr ⟨fun i => f i.succ,rfl,?_,?_⟩⟩
      · simpa [f0] using fs 0
      · simpa [Fin.succ_last] using fl
      · intro j
        exact fs j.succ

theorem one_iff {n k : ℕ} : OMA.S_oeis_a338024.Solvable n k ↔
    Reach k (fun _ : Fin n => 0) (fun _ => 1) := reach_iff_timed.symm

theorem exact_one {n k : ℕ} (upper : Reach k (fun _ : Fin n => 0) (fun _ => 1))
    (lower : ∀ j, Reach j (fun _ : Fin n => 0) (fun _ => 1) → k≤j) :
    OMA.S_oeis_a338024.a n = k := by
  have h : OMA.S_oeis_a338024.Solvable n k := one_iff.mpr upper
  have ne : Set.Nonempty {j : ℕ | OMA.S_oeis_a338024.Solvable n j} := ⟨k,h⟩
  exact le_antisymm (Nat.sInf_le h) (lower _ (one_iff.mp (Nat.sInf_mem ne)))

end HanoiCert
