import RegisteredRows
import CutIncidence

/-!
# Erasing one positive-composition boundary is the registered join

For the ordered partitions in MathOverflow 515645, the canonical merged reduction
`mo-515645.R1.H2.R1` uses two multinomial support tests and a monotone surjection
between consecutive rank indices. This file proves equality with the cut encoding
on the whole native tuple domain, including tuples of zero mass, for all n and k.
-/

namespace RegisteredCuts
open Finset
open scoped Classical

def Supported {n r : ℕ} (s : Fin r → Fin (n+1)) : Prop :=
  (∀ i, 0 < (s i).val) ∧ ∑ i, (s i).val = n

/-- The exact projected weight used by the registered H1. -/
noncomputable def mass {n r : ℕ} (s : Fin r → Fin (n+1)) : ℚ :=
  ((if (∀ i, 0 < (s i).val) ∧ ∑ i, (s i).val = n then
      n.factorial / (∏ i, (s i).val.factorial) else 0 : ℕ) : ℚ)

/-- Adapted from the Dec 3 independent shape-support audit for MO 515645. -/
theorem mass_pos_iff {n r : ℕ} (s : Fin r → Fin (n+1)) : 0 < mass s ↔ Supported s := by
  classical
  unfold mass
  split_ifs with h
  · refine iff_of_true ?_ h
    have hp := Nat.multinomial_pos univ (fun i => (s i).val)
    unfold Nat.multinomial at hp
    rw [h.2] at hp
    exact_mod_cast hp
  · exact iff_of_false (by norm_num) h

theorem joined_iff_cut {n k : ℕ} (coarse : Fin k → Fin (n+1)) (fine : Fin (k+1) → Fin (n+1))
    (hs : Supported coarse) (ht : Supported fine) :
    Joined coarse fine ↔ ∃ c ∈ CutIncidence.cuts (parts fine),
      CutIncidence.cuts (parts coarse) = (CutIncidence.cuts (parts fine)).erase c := by
  have pos {r : ℕ} (u : Fin r → Fin (n+1)) (hu : Supported u) :
      ∀ a ∈ parts u, 0 < a := by simpa [parts] using hu.1
  have sum {r : ℕ} (u : Fin r → Fin (n+1)) (hu : Supported u) :
      (parts u).sum = n := by simpa [parts,List.sum_ofFn] using hu.2
  exact (joined_iff_lists coarse fine).trans
    (CutIncidence.merge_iff_cut (parts fine) (parts coarse) (pos fine ht) (pos coarse hs)
      ((sum fine ht).trans (sum coarse hs).symm))

/-- The left-hand side unfolds to the `joins` inside the canonical reduction's H1
(and H2). The same equivalence applies on and off the positive-mass support. -/
theorem registered_joins_iff_cut {n k : ℕ} (coarse : Fin k → Fin (n+1))
    (fine : Fin (k+1) → Fin (n+1)) :
    (0 < mass coarse ∧ 0 < mass fine ∧ Joined coarse fine) ↔
    (Supported coarse ∧ Supported fine ∧ ∃ c ∈ CutIncidence.cuts (parts fine),
      CutIncidence.cuts (parts coarse) = (CutIncidence.cuts (parts fine)).erase c) := by
  rw [mass_pos_iff, mass_pos_iff]
  constructor
  · rintro ⟨hs,ht,h⟩
    exact ⟨hs,ht,(joined_iff_cut coarse fine hs ht).mp h⟩
  · rintro ⟨hs,ht,h⟩
    exact ⟨hs,ht,(joined_iff_cut coarse fine hs ht).mpr h⟩

/-- Indexed fine first, like the `E` inside the registered certificate. -/
def cutEdge {n k : ℕ} (fine : Fin (k+1) → Fin (n+1)) (coarse : Fin k → Fin (n+1)) : Prop :=
  Supported coarse ∧ Supported fine ∧ ∃ c ∈ CutIncidence.cuts (parts fine),
    CutIncidence.cuts (parts coarse) = (CutIncidence.cuts (parts fine)).erase c

/-- The required balance and cap equations, parametrized only by the incidence relation.
All indices still range over the original full native tuple types. -/
noncomputable def flowSystem (n k : ℕ)
    (E : (Fin (k+1) → Fin (n+1)) → (Fin k → Fin (n+1)) → Prop) : Prop :=
  let w := @mass n (k+1)
  let v := @mass n k
  let c s t := @ite ℚ (E s t) (Classical.propDecidable _)
    (w s * v t / (∑ u, @ite ℚ (E s u) (Classical.propDecidable _) (v u) 0)) 0
  let L t := ∑ s, c s t
  let m (q : (Fin k → Fin (n+1)) → ℚ) s := (∑ t, c s t * q t) / w s
  ∃ μ : ℚ, 1 ≤ μ ∧ ∃ q, (∀ s t, E s t → q t ≤ 1 + m q s) ∧
    ∀ t, ∑ s, c s t * (1 + m q s - q t) = min (v t) (μ * L t)

/-- Direct rewrite of the registered, merged H1. This theorem leaves the two
exceptional finite flow conditions to be discharged. -/
theorem registered_H1_iff_cut_system : OMA.R_mo_515645_R1_H2_R1.H1 ↔
    ∀ (n k : ℕ), k < n →
      (k+1).factorial * Nat.stirlingSecond n (k+1) ≤ k.factorial * Nat.stirlingSecond n k →
      11*k+2 < 8*n → n ≤ 34 → flowSystem n k cutEdge := by
  have edge (n k : ℕ) :
      (fun (s : Fin (k+1) → Fin (n+1)) (t : Fin k → Fin (n+1)) =>
        0 < mass t ∧ 0 < mass s ∧ Joined t s) = cutEdge := by
    funext s t
    exact propext (registered_joins_iff_cut t s)
  change (∀ (n k : ℕ), k < n →
      (k+1).factorial * Nat.stirlingSecond n (k+1) ≤ k.factorial * Nat.stirlingSecond n k →
      11*k+2 < 8*n → n ≤ 34 → flowSystem n k (fun s t => 0 < mass t ∧ 0 < mass s ∧ Joined t s)) ↔ _
  simp only [edge]

end RegisteredCuts
