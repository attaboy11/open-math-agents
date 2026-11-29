import NativeGate

/-! The smallest possible length of a transfer to the adjacent peg is determined by the
first move of the largest disk. Unneeded later moves of that disk disappear on projection. -/
namespace HanoiGate
open OMA.S_oeis_a338089

private theorem joinPaths {n i j : ℕ} {s u t : Config n}
    (a : Reach i s u) (b : Reach j u t) : Reach (i+j) s t := by
  induction i generalizing s with
  | zero => change s = u at a; simpa [a] using b
  | succ i ih =>
    obtain ⟨v,hv,hrest⟩ := a
    rw [Nat.succ_add]
    exact ⟨v,hv,ih hrest⟩

private theorem projectPath {n k : ℕ} {s t : Config (n+1)} (h : Reach k s t) :
    ∃ j ≤ k, Reach j (small s) (small t) := by
  induction k generalizing s with
  | zero =>
    change s = t at h
    exact ⟨0,le_rfl,congrArg small h⟩
  | succ k ih =>
    obtain ⟨v,sv,vt⟩ := h
    obtain ⟨j,hj,path⟩ := ih vt
    rcases split_step sv with hs | hb
    · exact ⟨j+1,by omega,small v,hs.2,path⟩
    · exact ⟨j,by omega,hb.1 ▸ path⟩

private theorem carryPath {n k : ℕ} {s t : Config n} (p : Fin 4) (h : Reach k s t) :
    Reach k (attach s p) (attach t p) := by
  induction k generalizing s with
  | zero =>
    change s = t at h
    exact congrArg (fun a => attach a p) h
  | succ k ih =>
    obtain ⟨v,sv,vt⟩ := h
    exact ⟨attach v p,lift_step p sv,ih vt⟩

private theorem firstCrossing {n k : ℕ} {s t : Config (n+1)} (h : Reach k s t)
    (hs : big s = 0) (ht : big t = 1) :
    ∃ (u : Config n) (l r : ℕ), clear u 0 ∧ Reach l (small s) u ∧
      Reach r u (small t) ∧ l+1+r ≤ k := by
  induction k generalizing s with
  | zero =>
    change s = t at h
    subst t
    have bad : (0 : Fin 4) = 1 := hs.symm.trans ht
    exact (by decide : (0 : Fin 4) ≠ 1) bad |>.elim
  | succ k ih =>
    obtain ⟨v,sv,vt⟩ := h
    rcases split_step sv with ha | hb
    · obtain ⟨u,l,r,free,sl,rt,bound⟩ := ih vt (ha.1.trans hs)
      exact ⟨u,l+1,r,free,⟨small v,ha.2,sl⟩,rt,by omega⟩
    · obtain ⟨r,hr,rt⟩ := projectPath vt
      exact ⟨small s,0,r,hs ▸ hb.2.2,rfl,hb.1 ▸ rt,by omega⟩

/-- For arbitrary configurations of smaller disks, a transfer of the largest disk
from 0 to 1 is possible within the budget iff two smaller-disk paths meet at a
configuration empty on 0 and 1, with one move left to transfer the largest disk. -/
theorem adjacent_iff {n budget : ℕ} (s t : Config n) :
    (∃ k ≤ budget, Reach k (attach s 0) (attach t 1)) ↔
    ∃ (u : Config n) (l r : ℕ), clear u 0 ∧ Reach l s u ∧ Reach r u t ∧ l+1+r ≤ budget := by
  constructor
  · rintro ⟨k,hk,path⟩
    obtain ⟨u,l,r,free,left,right,bound⟩ := firstCrossing path (by simp) (by simp)
    exact ⟨u,l,r,free,by simpa using left,by simpa using right,by omega⟩
  · rintro ⟨u,l,r,free,left,right,bound⟩
    have one : Reach (r+1) (attach u 0) (attach t 1) :=
      ⟨attach u 1,cross_step free,carryPath 1 right⟩
    refine ⟨l+(r+1),by omega,joinPaths (carryPath 0 left) one⟩

#print axioms adjacent_iff
end HanoiGate
