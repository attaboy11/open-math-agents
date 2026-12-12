import Range
import Sharp
import OMAReductions.R_oeis_a239963_R1

namespace TriangularBound
open TriangularSharp

/-- A single bound on the triangular index, for every prime in (3,B]. -/
def Covers (B m : ℕ) : Prop :=
  ∀ p : ℕ, Nat.Prime p → 3 < p → p ≤ B → Found p m

theorem frontier (B : ℕ) : Covers B 18 ↔ B < 10391 := by
  constructor
  · intro covers
    by_contra! h
    obtain ⟨k,hpos,hk,_,hg⟩ := covers 10391 prime10391 (by decide) h
    exact lower10391 k hpos (by omega) hg
  · intro hi p hp h3 hb
    exact upper p hp h3 (by omega)

theorem exact_index (B m : ℕ) (lo : 1151 ≤ B) (hi : B < 10391) :
    Covers B m ↔ 18 ≤ m := by
  constructor
  · intro covers
    obtain ⟨k,hpos,hk,_,hg⟩ := covers 1151 prime1151 (by decide) lo
    by_contra! h
    exact lower1151 k hpos (by omega) hg
  · intro h p hp h3 hb
    obtain ⟨k,hpos,hk,ht,hg⟩ := (frontier B).mpr hi p hp h3 hb
    exact ⟨k,hpos,by omega,ht,hg⟩

theorem next_index (m : ℕ) : Covers 10391 m ↔ 19 ≤ m := by
  constructor
  · intro covers
    obtain ⟨k,hpos,hk,_,hg⟩ := covers 10391 prime10391 (by decide) le_rfl
    by_contra! h
    exact lower10391 k hpos (by omega) hg
  · intro h p hp h3 hb
    rcases hb.eq_or_lt with rfl|hlt
    · obtain ⟨k,hpos,hk,ht,hg⟩ := lastPrime
      exact ⟨k,hpos,by omega,ht,hg⟩
    · obtain ⟨k,hpos,hk,ht,hg⟩ := upper p hp h3 hlt
      exact ⟨k,hpos,by omega,ht,hg⟩

theorem original_step : OMA.R_oeis_a239963_R1.H1 := registered

#print axioms original_step
#print axioms frontier
#print axioms exact_index
#print axioms next_index
end TriangularBound
