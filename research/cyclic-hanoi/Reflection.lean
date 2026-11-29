import Split
import One

namespace HanoiGate
open OMA.S_oeis_a338089

def reflected {n : ℕ} (s : Config n) : Config n := fun d => 1 - s d

private theorem reflect_step {n : ℕ} {s t : Config n} (h : Step s t) :
    Step (reflected t) (reflected s) := by
  obtain ⟨d,leg,rfl⟩ := h
  refine ⟨d,?_,?_⟩
  · intro e he
    have hne := ne_of_lt he
    have le := leg e he
    simp only [reflected, Function.update_of_ne hne, Function.update_self]
    constructor
    · intro eq
      exact le.2 (by apply_fun fun z : Fin 4 => 1-z at eq; simpa [add_comm] using eq)
    · intro eq
      exact le.1 (by apply_fun fun z : Fin 4 => 1-z at eq; convert eq using 1 <;> abel)
  · funext j
    by_cases hj : j = d
    · subst j
      simp [reflected]
      abel
    · simp [reflected, hj]

private theorem appendOne {n k : ℕ} {s v t : Config n}
    (h : Reach k s v) (e : Step v t) : Reach (k+1) s t := by
  induction k generalizing s with
  | zero => change s = v at h; exact ⟨t,h ▸ e,rfl⟩
  | succ k ih =>
    obtain ⟨u,su,uv⟩ := h
    exact ⟨u,su,ih uv⟩

theorem reverse_reflect {n k : ℕ} {s t : Config n} (h : Reach k s t) :
    Reach k (reflected t) (reflected s) := by
  induction k generalizing s with
  | zero => change s = t at h; exact congrArg reflected h.symm
  | succ k ih =>
    obtain ⟨u,su,ut⟩ := h
    exact appendOne (ih ut) (reflect_step su)

@[simp] private theorem twice {n : ℕ} (s : Config n) : reflected (reflected s) = s := by
  funext d
  simp [reflected]

@[simp] private theorem reflected_one {n : ℕ} :
    reflected (fun _ : Fin n => 1) = (fun _ => 0) := by
  funext d
  simp [reflected]

@[simp] private theorem reflected_zero {n : ℕ} :
    reflected (fun _ : Fin n => 0) = (fun _ => 1) := by
  funext d
  simp [reflected]

private theorem constant_attach {n : ℕ} (p : Fin 4) :
    attach (fun _ : Fin n => p) p = (fun _ => p) := by
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [attach]

/-- An exact smaller-board test for the registered adjacent-peg transfer, with both paths
starting at zero. Reflection converts the return leg into a second forward search. -/
theorem adjacent_corner {n budget : ℕ} :
    (∃ k ≤ budget, OMA.S_oeis_a338024.Solvable (n+1) k) ↔
    ∃ (u : Config n) (l r : ℕ), clear u 0 ∧
      Reach l (fun _ => 0) u ∧ Reach r (fun _ => 0) (reflected u) ∧ l+1+r ≤ budget := by
  simp_rw [HanoiCert.one_iff]
  rw [← constant_attach (n := n) 0, ← constant_attach (n := n) 1, adjacent_iff]
  constructor
  · rintro ⟨u,l,r,free,left,right,bound⟩
    exact ⟨u,l,r,free,left,by simpa using reverse_reflect right,bound⟩
  · rintro ⟨u,l,r,free,left,right,bound⟩
    exact ⟨u,l,r,free,left,by simpa using reverse_reflect right,bound⟩

#print axioms adjacent_corner
end HanoiGate
