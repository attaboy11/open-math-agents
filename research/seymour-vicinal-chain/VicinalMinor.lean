import MinorCertificate
import Vicinal

namespace SeymourCertificates
open OMA.S_opg_seymours_self_minor_conjecture

/-- A graph admitting an infinite chain in its vicinal preorder has a proper self-minor.
The vertices in the chain can be adjacent and their neighborhoods need not be equal. -/
theorem proper_of_vicinal_chain {V : Type*} (G : SimpleGraph V) (a : ℕ → V)
    (ha : Function.Injective a)
    (dom : ∀ n z, z ≠ a (n+1) → G.Adj (a n) z → G.Adj (a (n+1)) z) :
    ∃ B : V → Set V, IsSelfMinorModel G B ∧ IsProperModel G B := by
  obtain ⟨f, hf, hedges, hmiss⟩ := vicinal_shift G a ha dom
  exact proper_of_injective_hom G f hf hedges ⟨a 0, hmiss⟩
end SeymourCertificates

#print axioms SeymourCertificates.proper_of_vicinal_chain
