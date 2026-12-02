import TreeBound

/-! Independent guards for the universal bound, abstract attainment, and k = 7. -/

open SeparatedTree

example (k : ℕ) (hk : 3≤k) (t : Tree) (h : t.maxCross+3 ≤ k) :
    t.leaves ≤ 2^(k-2) := by
  have bound := t.bound (k-3) (by omega)
  simpa only [show k-3+1 = k-2 by omega] using bound

example (k : ℕ) (hk : 3≤k) : ∃ t : Tree, t.maxCross+3 ≤ k ∧ t.leaves = 2^(k-2) := by
  obtain ⟨t,hl,ht⟩ := Tree.sharp (k-3)
  exact ⟨t,by omega,by simpa only [show k-3+1=k-2 by omega] using ht⟩

example (t : Tree) (h : t.maxCross ≤ 4) : t.leaves ≤ 32 := t.bound 4 h

#print axioms SeparatedTree.capacity_split
#print axioms SeparatedTree.Tree.leaves_le_capacity
#print axioms SeparatedTree.Tree.bound
#print axioms SeparatedTree.Tree.exists_optimal
#print axioms SeparatedTree.Tree.sharp
