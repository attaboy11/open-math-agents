import Mathlib.Combinatorics.SimpleGraph.Basic

namespace SeymourCertificates

variable {V : Type*}

private noncomputable def shift (a : ℕ → V) (x : V) : V := by
  classical
  exact if h : ∃ n, a n = x then a (h.choose + 1) else x

private theorem shift_on (a : ℕ → V) (ha : Function.Injective a) (n : ℕ) :
    shift a (a n) = a (n + 1) := by
  have hx : ∃ i, a i = a n := ⟨n, rfl⟩
  simp only [shift, dif_pos hx, ha hx.choose_spec]

private theorem shift_off (a : ℕ → V) {x : V} (hx : ¬ ∃ n, a n = x) :
    shift a x = x := by simp [shift, hx]

/-- Shifting a one-way chain of vertices, each dominated by its successor in the
vicinal preorder, embeds every edge of the original graph and omits the first vertex. -/
theorem vicinal_shift (G : SimpleGraph V) (a : ℕ → V) (ha : Function.Injective a)
    (dom : ∀ n z, z ≠ a (n + 1) → G.Adj (a n) z → G.Adj (a (n + 1)) z) :
    ∃ f : V → V, Function.Injective f ∧
      (∀ {u v}, G.Adj u v → G.Adj (f u) (f v)) ∧ ∀ v, f v ≠ a 0 := by
  classical
  refine ⟨shift a, ?_, ?_, ?_⟩
  · intro x y h
    by_cases hx : ∃ i, a i = x
    · obtain ⟨i, rfl⟩ := hx
      rw [shift_on a ha] at h
      by_cases hy : ∃ j, a j = y
      · obtain ⟨j, rfl⟩ := hy
        rw [shift_on a ha] at h
        exact congrArg a (Nat.succ.inj (ha h))
      · rw [shift_off a hy] at h
        exact (hy ⟨_, h⟩).elim
    · rw [shift_off a hx] at h
      by_cases hy : ∃ j, a j = y
      · obtain ⟨j, rfl⟩ := hy
        rw [shift_on a ha] at h
        exact (hx ⟨_, h.symm⟩).elim
      · simpa [shift_off a hy] using h
  · have ordered (i j : ℕ) (hij : i < j) (h : G.Adj (a i) (a j)) :
        G.Adj (a (i+1)) (a (j+1)) := by
      have h₁ : a i ≠ a (j+1) := fun e => (by omega : i ≠ j+1) (ha e)
      have h₂ : a (j+1) ≠ a (i+1) := fun e => (by omega : j+1 ≠ i+1) (ha e)
      exact dom i _ h₂ (dom j _ h₁ h.symm).symm
    intro x y hxy
    by_cases hx : ∃ i, a i = x
    · obtain ⟨i, rfl⟩ := hx
      rw [shift_on a ha]
      by_cases hy : ∃ j, a j = y
      · obtain ⟨j, rfl⟩ := hy
        rw [shift_on a ha]
        rcases lt_trichotomy i j with hij | rfl | hji
        · exact ordered i j hij hxy
        · exact (hxy.ne rfl).elim
        · exact (ordered j i hji hxy.symm).symm
      · rw [shift_off a hy]
        exact dom i _ (fun e => hy ⟨_, e.symm⟩) hxy
    · rw [shift_off a hx]
      by_cases hy : ∃ j, a j = y
      · obtain ⟨j, rfl⟩ := hy
        rw [shift_on a ha]
        exact (dom j _ (fun e => hx ⟨_, e.symm⟩) hxy.symm).symm
      · rwa [shift_off a hy]
  · intro x
    by_cases hx : ∃ i, a i = x
    · obtain ⟨i, rfl⟩ := hx
      rw [shift_on a ha]
      exact fun h => Nat.succ_ne_zero _ (ha h)
    · rw [shift_off a hx]
      exact fun h => hx ⟨0, h.symm⟩

end SeymourCertificates
