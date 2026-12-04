import SymmetricOrbit
import PackingArea

namespace A214294Extrema
open Finset OMA.S_oeis_a214294 A214294Glue

def halfTurn (n : ℕ) (x : ℕ × ℕ) : ℕ × ℕ := (n-1-x.1, n-1-x.2)

theorem half_even {n : ℕ} (hn : Even n) {F : Finset (Finset (ℕ × ℕ))}
    (h : IsPacking n F) (symm : ∀ s ∈ F, s.image (halfTurn n) ∈ F) : 2 ∣ F.card := by
  classical
  let S := F.biUnion id
  obtain ⟨k,hk⟩ := hn
  have bound (x : ℕ × ℕ) (hx : x ∈ S) : x.1 < n ∧ x.2 < n := by
    simpa [board] using covered_subset_board h hx
  have stable (x : ℕ × ℕ) (hx : x ∈ S) : halfTurn n x ∈ S := by
    obtain ⟨t,ht,hx⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨t.image (halfTurn n), symm t ht, mem_image.mpr ⟨x,hx,rfl⟩⟩
  let C (r : ℕ) := S.filter (fun x => x.1 % 2 = r)
  have grow (r : ℕ) (hr : r ≤ 1) : (C r).card ≤ (C (1-r)).card := by
    apply Finset.card_le_card_of_injOn (halfTurn n)
    · intro x hx
      obtain ⟨hx,he⟩ := mem_filter.mp hx
      have bx := (bound x hx).1
      exact mem_filter.mpr ⟨stable x hx, by simp only [halfTurn]; omega⟩
    · intro x hx y hy hh
      obtain ⟨bx,cx⟩ := bound x (mem_filter.mp hx).1
      obtain ⟨by',cy⟩ := bound y (mem_filter.mp hy).1
      have h1 := congrArg Prod.fst hh
      have h2 := congrArg Prod.snd hh
      simp only [halfTurn] at h1 h2
      exact Prod.ext (by omega) (by omega)
  have z := grow 0 (by decide)
  have o := grow 1 (by decide)
  have eq : (C 0).card = (C 1).card := by simpa using le_antisymm z o
  have oddEq : C 1 = S.filter (fun x => ¬ x.1%2 = 0) := by
    apply Finset.filter_congr
    intro x _
    have hm := Nat.mod_lt x.1 (by decide : 0 < 2)
    omega
  have sum := S.card_filter_add_card_filter_not (fun x => x.1%2=0)
  change (C 0).card + _ = S.card at sum
  rw [← oddEq, ← eq] at sum
  change _ = (F.biUnion id).card at sum
  rw [A214294Area.covered_card h] at sum
  omega

theorem half_of_quarter {n : ℕ} {F : Finset (Finset (ℕ × ℕ))}
    (h : ∀ s ∈ F, s.image (A214294Sym.turn n) ∈ F) :
    ∀ s ∈ F, s.image (halfTurn n) ∈ F := by
  intro s hs
  have hs' := h _ (h _ hs)
  rw [Finset.image_image] at hs'
  exact hs'

end A214294Extrema
