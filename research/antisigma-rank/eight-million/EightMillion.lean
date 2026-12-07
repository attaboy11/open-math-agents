import PrefixFromCheck
import Checked8M
namespace AntisigmaPacked
open OMA.S_oeis_a231364 AntisigmaCensus

theorem eight_million_census {n : ℕ} (bound : n≤8000000) : P n ↔ n∈hits :=
  PackedAntisigma.prefix_from_checked (N:=8000000) (h:=12) (by decide) (by decide +kernel)
    legacyPackedCheckEightMillion bound

theorem rank_nine_interval : 8000000 < Nat.nth P 8 ∧ Nat.nth P 8 ≤ 29886159 := by
  classical
  have ct : @Nat.count P (Classical.decPred P) 8000001 = (hits.filter (· <8000001)).card := by
    rw [Nat.count_eq_card_filter_range]
    apply congrArg Finset.card
    ext i
    simp only [Finset.mem_filter,Finset.mem_range]
    constructor
    · rintro ⟨hi,hp⟩
      exact ⟨(eight_million_census (by omega)).mp hp,hi⟩
    · rintro ⟨hi,lt⟩
      exact ⟨lt,registered_hits hi⟩
  have count : (hits.filter (· <8000001)).card = 8 := by decide +kernel
  have witness : P 29886159 := registered_hits (by decide +kernel)
  have bound := Nat.le_nth_count' (p:=P) (n:=8000001) ⟨29886159,witness,by decide⟩
  rw [ct,count] at bound
  exact ⟨bound,both_upper_bounds.1⟩

#print axioms eight_million_census
#print axioms rank_nine_interval
end AntisigmaPacked
