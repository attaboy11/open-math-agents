import VicinalMinor

/-! Verify the asserted special case with the original branch-set definitions and properness criterion. -/

open OMA.S_opg_seymours_self_minor_conjecture
open SeymourCertificates

theorem independent_guard {V : Type*} (G : SimpleGraph V) (a : ℕ → V)
    (ha : Function.Injective a)
    (dom : ∀ n z, z ≠ a (n+1) → G.Adj (a n) z → G.Adj (a (n+1)) z) :
    ∃ B : V → Set V,
      ((∀ v, (G.induce (B v)).Connected) ∧
        (Pairwise fun u v => Disjoint (B u) (B v)) ∧
        ∀ u v, G.Adj u v → ∃ x ∈ B u, ∃ y ∈ B v, G.Adj x y) ∧
      ((∃ w, ∀ v, w ∉ B v) ∨ (∃ v, (B v).Nontrivial) ∨
        ∃ u v x y, u ≠ v ∧ ¬ G.Adj u v ∧ x ∈ B u ∧ y ∈ B v ∧ G.Adj x y) :=
  proper_of_vicinal_chain G a ha dom

#print axioms independent_guard
#print axioms SeymourCertificates.proper_of_vicinal_chain
#print axioms SeymourCertificates.vicinal_shift
#print axioms SeymourCertificates.proper_of_injective_hom
