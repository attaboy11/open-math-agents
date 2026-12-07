import SigmaCensus

namespace AntisigmaCensus
open OMA.S_oeis_a231364 Finset

def hits : Finset ℕ :=
  {1,2,5,6,8585,8586,16119,16120,29886159,29886160}

private theorem hits_pair {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a ≠ b)
    (hc : antisigma a = antisigma b) : P a ∧ P b :=
  ⟨⟨ha,b,hb,hab.symm,hc.symm⟩,⟨hb,a,ha,hab,hc⟩⟩

theorem registered_hits {n : ℕ} (hn : n ∈ hits) : P n := by
  have p1 := hits_pair (by decide) (by decide) (by decide) pair1
  have p5 := hits_pair (by decide) (by decide) (by decide) pair5
  have p8585 := hits_pair (by decide) (by decide) (by decide) pair8585
  have p16119 := hits_pair (by decide) (by decide) (by decide) pair16119
  have p29886159 := hits_pair (by decide) (by decide) (by decide) pair29886159
  simp only [hits,Finset.mem_insert,Finset.mem_singleton] at hn
  rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | exact p1.1 | exact p1.2 | exact p5.1 | exact p5.2 |
    exact p8585.1 | exact p8585.2 | exact p16119.1 | exact p16119.2 |
    exact p29886159.1 | exact p29886159.2

private theorem count_lower (k : ℕ) :
    (hits.filter (· < k)).card ≤ @Nat.count P (Classical.decPred P) k := by
  classical
  rw [Nat.count_eq_card_filter_range]
  apply card_le_card
  intro i hi
  exact mem_filter.mpr ⟨mem_range.mpr (mem_filter.mp hi).2,registered_hits (mem_filter.mp hi).1⟩

theorem both_upper_bounds : Nat.nth P 8 ≤ 29886159 ∧ Nat.nth P 9 ≤ 29886160 := by
  classical
  have first : (hits.filter (· < 29886160)).card = 9 := by decide +kernel
  have second : (hits.filter (· < 29886161)).card = 10 := by decide +kernel
  constructor
  · apply Nat.le_of_lt_succ
    apply Nat.nth_lt_of_lt_count
    exact lt_of_lt_of_le (by rw [first]; decide) (count_lower _)
  · apply Nat.le_of_lt_succ
    apply Nat.nth_lt_of_lt_count
    exact lt_of_lt_of_le (by rw [second]; decide) (count_lower _)

theorem both_from_census (complete : ∀ n ≤ 29886160, P n → n∈hits) :
    OMA.R_oeis_a231364_R1.H1 ∧ OMA.R_oeis_a231364_R1.H2 := by
  classical
  have count_le {k : ℕ} (hk : k≤29886160) :
      @Nat.count P (Classical.decPred P) k = (hits.filter (· < k)).card := by
    rw [Nat.count_eq_card_filter_range]
    apply congrArg card
    ext i
    simp only [mem_filter,mem_range]
    constructor
    · exact fun h => ⟨complete i (by omega) h.2,h.1⟩
    · exact fun h => ⟨h.2,registered_hits h.1⟩
  have e8 : (hits.filter (· < 29886159)).card = 8 := by decide +kernel
  have e9 : (hits.filter (· < 29886160)).card = 9 := by decide +kernel
  constructor
  · change Nat.nth P 8 = 29886159
    rw [← e8,← count_le (k:=29886159) (by decide)]
    exact Nat.nth_count (registered_hits (by decide +kernel))
  · change Nat.nth P 9 = 29886160
    rw [← e9,← count_le (k:=29886160) (by decide)]
    exact Nat.nth_count (registered_hits (by decide +kernel))

#print axioms both_upper_bounds
#print axioms both_from_census
end AntisigmaCensus
