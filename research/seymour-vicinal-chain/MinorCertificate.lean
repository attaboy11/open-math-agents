import OMAStatements.S_opg_seymours_self_minor_conjecture

/-! A non-surjective injective edge-preserving map gives singleton branch sets.
Neither edge reflection, connectedness nor countability is required. -/

namespace SeymourCertificates
open OMA.S_opg_seymours_self_minor_conjecture

/-- An injective endomorphism omitting a vertex exhibits a proper self-minor. -/
theorem proper_of_injective_hom {V : Type*} (G : SimpleGraph V) (f : V → V)
    (hinj : Function.Injective f) (hedge : ∀ {u v}, G.Adj u v → G.Adj (f u) (f v))
    (hmiss : ∃ w, ∀ v, f v ≠ w) :
    ∃ B : V → Set V, IsSelfMinorModel G B ∧ IsProperModel G B := by
  refine ⟨fun v => {f v}, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro v
    rw [SimpleGraph.induce_singleton_eq_top]
    exact SimpleGraph.connected_top_iff.mpr ⟨⟨f v, rfl⟩⟩
  · intro u v huv
    exact Set.disjoint_singleton.mpr (fun h => huv (hinj h))
  · intro u v huv
    exact ⟨f u, rfl, f v, rfl, hedge huv⟩
  · obtain ⟨w, hw⟩ := hmiss
    exact Or.inl ⟨w, fun v h => hw v (Set.mem_singleton_iff.mp h).symm⟩

theorem proper_of_nonsurjective_hom {V : Type*} (G : SimpleGraph V) (f : V → V)
    (hinj : Function.Injective f) (hedge : ∀ {u v}, G.Adj u v → G.Adj (f u) (f v))
    (hns : ¬ Function.Surjective f) :
    ∃ B : V → Set V, IsSelfMinorModel G B ∧ IsProperModel G B := by
  classical
  apply proper_of_injective_hom G f hinj hedge
  simpa only [Function.Surjective, not_forall, not_exists] using hns

end SeymourCertificates
