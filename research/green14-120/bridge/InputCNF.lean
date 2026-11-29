import Bridge

namespace OMA.Endpoint120

open Std.Sat

def apWidth (red : Bool) := if red then 2 else 14

def rows (red : Bool) : List (CNF.Clause Nat) :=
  let w := apWidth red
  (List.range (217 / w)).flatMap fun k =>
    let d := k+1
    (List.range (218 - w*d)).map fun a =>
      (List.range (w+1)).map fun t => (a+t*d, !red)

def caseFormula (p : Nat) : CNF Nat :=
  ⟨(rows true ++ rows false ++
    (List.range (p-108)).map (fun i => [(108+i,false)]) ++
    [[(p,true)], [(217,false)]]).toArray⟩

private theorem row_true (red : Bool) (c : Nat → Bool) (hc : ¬Goal 218 c)
    {cl : CNF.Clause Nat} (hm : cl ∈ rows red) : cl.eval c = true := by
  obtain ⟨k, _, h⟩ := List.mem_flatMap.mp hm
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
  have hab := List.mem_range.mp ha
  rw [CNF.Clause.eval, List.any_eq_true]
  by_contra hnone
  apply hc
  refine ⟨red,a,k+1,by omega,?_,?_⟩
  · change a + apWidth red * (k+1) < 218
    omega
  · intro t ht
    change t.val ≤ apWidth red at ht
    have hm : (a+t.val*(k+1), !red) ∈
        (List.range (apWidth red+1)).map (fun t => (a+t*(k+1), !red)) :=
      List.mem_map.mpr ⟨t.val,List.mem_range.mpr (by omega),rfl⟩
    by_contra hne
    apply hnone
    refine ⟨(a+t.val*(k+1), !red),hm,?_⟩
    cases red <;> cases hv : c (a+t.val*(k+1)) <;> simp_all

theorem caseFormula_true (p : Nat) (c : Nat → Bool)
    (hc : ¬Goal 218 c) (hp : c p = true)
    (hi : ∀ x, 108 ≤ x → x < p → c x = false) (hlast : c 217 = false) :
    (caseFormula p).eval c = true := by
  unfold caseFormula CNF.eval
  rw [List.all_toArray, List.all_eq_true]
  intro cl hm
  simp only [List.mem_append, List.mem_map, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with (((h | h) | ⟨i, hi', rfl⟩) | (rfl | rfl))
  · exact row_true true c hc h
  · exact row_true false c hc h
  · have hv := hi (108+i) (by omega) (by omega)
    simp [hv]
  · simp [hp]
  · simp [hlast]

theorem h4OfUnsat (a : (caseFormula 120).Unsat) (b : (caseFormula 121).Unsat)
    (d : (caseFormula 122).Unsat) : OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1.H4 := by
  apply withExtendedBoard
  intro p hmin hmax c hgoal hp hmid hend
  have accepted := caseFormula_true p c hgoal hp hmid hend
  rcases (show p=120 ∨ p=121 ∨ p=122 by omega) with h | h | h
  · subst p
    rw [a c] at accepted
    contradiction
  · subst p
    rw [b c] at accepted
    contradiction
  · subst p
    rw [d c] at accepted
    contradiction

end OMA.Endpoint120
