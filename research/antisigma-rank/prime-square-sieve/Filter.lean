import Parity

namespace AntisigmaSearch.Pruning
open OMA.S_oeis_a231364

/-- All candidate lower endpoints after the divisibility and square-support restrictions. -/
def candidate (n d : ℕ) : Prop :=
  let shaped := squareOrDouble n ∨ squareOrDouble (n+d)
  (d=1 ∧ (2 ∣ n+d ∨ shaped)) ∨
  (d=2 ∧ 2 ∣ n+d ∧ shaped) ∨
  (d=3 ∧ 6 ∣ n+d ∧ shaped) ∨
  (d=4 ∧ 30 ∣ n+d)

theorem candidate_of_collision {n d : ℕ} (pos : 0<n) (bound : n≤29886160) (gap : 0<d)
    (hit : antisigma (n+d) = antisigma n) : candidate n d := by
  have support := upper_support pos bound hit
  have hi := all_mates_within_four pos bound hit
  unfold candidate
  dsimp only
  have h : d=1 ∨ d=2 ∨ d=3 ∨ d=4 := by omega
  rcases h with rfl | rfl | rfl | rfl
  · left
    refine ⟨rfl,?_⟩
    by_cases divisible : 2 ∣ n+1
    · exact Or.inl divisible
    · exact Or.inr (gap_one_square_endpoint pos (Nat.odd_iff.mpr (by omega)) hit)
  · exact Or.inr (Or.inl ⟨rfl,support.1 (by omega),gap_two_square_endpoint pos hit⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨rfl,support.2.1 (by omega),gap_three_square_endpoint pos bound hit⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨rfl,support.2.2 (by omega)⟩))

end AntisigmaSearch.Pruning
#print axioms AntisigmaSearch.Pruning.candidate_of_collision
