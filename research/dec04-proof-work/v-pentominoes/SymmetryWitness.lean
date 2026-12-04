import Packings

namespace A214294Finite
open Finset OMA.S_oeis_a214294

def quarterCell (n : ℕ) (x : Cell) : Cell := (x.2, n-1-x.1)

def quarterPlace (n : ℕ) (p : Placement) : Placement := ⟨p.j,n-3-p.i,p.b,1-p.a⟩

theorem quarter_cells {n : ℕ} {p : Placement} (h : valid n p) :
    (cells p).toFinset.image (quarterCell n) = (cells (quarterPlace n p)).toFinset := by
  rcases p with ⟨i,j,a,b⟩
  change i+3≤n ∧ j+3≤n ∧ a≤1 ∧ b≤1 at h
  obtain ⟨hi,_,ha,hb⟩ := h
  have e1 : n-1-(i+1)=n-3-i+1 := by omega
  have e2 : n-1-(i+2)=n-3-i := by omega
  have e0 : n-1-i=n-3-i+2 := by omega
  interval_cases a <;> interval_cases b <;> ext x <;>
    simp [cells,quarterPlace,quarterCell,e0,e1,e2] <;> tauto

theorem closed_of_checked {n : ℕ} {ps : List Placement}
    (h : cert n ps) (hc : ps.all (fun p => decide (quarterPlace n p ∈ ps))) :
    ∀ s ∈ pieces ps, s.image (quarterCell n) ∈ pieces ps := by
  intro s hs
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hs)
  have hv := (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).1) p hp
  rw [quarter_cells (of_decide_eq_true hv)]
  exact List.mem_toFinset.mpr <| List.mem_map.mpr ⟨quarterPlace n p,
    of_decide_eq_true ((List.all_eq_true.mp hc) p hp),rfl⟩

set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem closed34 : ∀ s ∈ pieces fourfold34, s.image (quarterCell 34) ∈ pieces fourfold34 :=
  closed_of_checked fourfold34_cert (by decide +kernel)

theorem closed36 : ∀ s ∈ pieces fourfold36, s.image (quarterCell 36) ∈ pieces fourfold36 :=
  closed_of_checked fourfold36_cert (by decide +kernel)
end A214294Finite
