import OMAReductions.R_KaplanskyUInvariant_u_invariant_values_variants_fifteen_R1

-- Credit: attaboy11. Restriction to a subspace, using the formal-conjectures
-- characteristic-not-two criterion and Mathlib's dimension comparison.
open QuadraticForm KaplanskyUInvariant

private theorem downward {F : Type} [Field F] [NeZero (2 : F)] {a b : ℕ}
    (hab : a ≤ b) (hb : b ∈ anisotropicDims F) : a ∈ anisotropicDims F := by
  obtain ⟨Q, hQ⟩ := mem_anisotropicDims_iff.mp hb
  have hdim : Module.finrank F (Fin a → F) ≤ Module.finrank F (Fin b → F) := by simpa
  obtain ⟨f, hf⟩ := finrank_le_iff_exists_linearMap.mp hdim
  apply mem_anisotropicDims_iff.mpr
  refine ⟨Q.comp f, fun x hx => hf ?_⟩
  exact (hQ (f x) hx).trans (map_zero f).symm

theorem OMA.solution : OMA.R_KaplanskyUInvariant_u_invariant_values_variants_fifteen_R1.H1 := by
  rintro ⟨F, hF, h2, h15, h16⟩
  refine ⟨F, hF, h2, h15, ?_⟩
  intro n hn
  by_contra! h
  exact h16 (downward (by omega : 16 ≤ n) hn)
