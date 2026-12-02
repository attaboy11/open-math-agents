import VicinalMinor

namespace SeymourCertificates
open OMA.S_opg_seymours_self_minor_conjecture

/-- A bipartite half-graph. The left neighborhoods are pairwise distinct. -/
def halfGraph : SimpleGraph (ℕ ⊕ ℕ) where
  Adj
    | .inl i, .inr j => j ≤ i
    | .inr j, .inl i => j ≤ i
    | _, _ => False
  symm := ⟨by rintro (a|a) (b|b) <;> simp⟩
  loopless := ⟨by rintro (a|a) <;> simp⟩

theorem halfGraph_proper : ∃ B, IsSelfMinorModel halfGraph B ∧ IsProperModel halfGraph B := by
  apply proper_of_vicinal_chain halfGraph Sum.inl Sum.inl_injective
  rintro n (j|j) _ h
  · exact False.elim h
  · exact Nat.le.step h

theorem halfGraph_strict (n : ℕ) :
    ∃ z, halfGraph.Adj (.inl (n+1)) z ∧ ¬halfGraph.Adj (.inl n) z :=
  ⟨.inr (n+1), Nat.le_refl _, Nat.not_succ_le_self _⟩

end SeymourCertificates
#print axioms SeymourCertificates.halfGraph_proper
