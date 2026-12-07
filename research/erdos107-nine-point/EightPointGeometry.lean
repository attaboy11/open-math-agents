import Mathlib

/-! A small integer realization of the eight-label obstruction from the companion
sharpness certificate.  Every five-point subset has a point lying on both sides
of chords spanned by the subset, in the exact convention of the integer
nine-point Erdős–Szekeres step. -/

namespace EightPointGeometry

def points : Fin 8 → ℤ × ℤ := ![(0,16), (5,16), (8,11), (9,0), (10,10), (11,9), (13,17), (14,18)]

def det (i j k : Fin 8) : ℤ :=
  ((points j).1 - (points i).1) * ((points k).2 - (points j).2) -
  ((points j).2 - (points i).2) * ((points k).1 - (points j).1)

theorem orderedX : StrictMono (fun i => (points i).1) := by
  change ∀ i j : Fin 8, i < j → (points i).1 < (points j).1
  decide +kernel

theorem generalPosition : ∀ i j k : Fin 8, i<j → j<k → det i j k ≠ 0 := by decide +kernel

theorem noPentagon : ¬ ∃ S : Finset (Fin 8), S.card = 5 ∧ ∀ b ∈ S,
    ¬ ((∃ p ∈ S, ∃ q ∈ S, p<b ∧ b<q ∧ det p b q < 0) ∧
       (∃ a ∈ S, ∃ c ∈ S, a<b ∧ b<c ∧ 0 < det a b c)) := by
  decide +kernel

end EightPointGeometry
#print axioms EightPointGeometry.orderedX
#print axioms EightPointGeometry.generalPosition
#print axioms EightPointGeometry.noPentagon
