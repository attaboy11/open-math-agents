import FiniteCriterion

namespace SquarePlusFactorial

/-- Distinct possible factorial indices up to `K`, listed in increasing order. -/
def indexPairs (K : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 K) ×ˢ (Finset.Icc 1 K)).filter fun p => p.1 < p.2

/-- The candidate numbers recovered from divisors of `j! - i!`. -/
def factorCandidates (i j : ℕ) : Finset ℕ :=
  let D := j.factorial - i.factorial
  D.divisors.image (fun u => j.factorial + ((D/u-u)/2)^2)

private theorem mem_candidates {n i j : ℕ} (hi : i ∈ indices n) (hj : j ∈ indices n)
    (hij : i < j) : n ∈ factorCandidates i j := by
  obtain ⟨hip,x,hx⟩ := mem_indices.mp hi
  obtain ⟨_,y,hy⟩ := mem_indices.mp hj
  obtain ⟨u,v,hu,_,hd,_,hn⟩ := factor_pair hip hij hx hy
  have positive : 0 < j.factorial-i.factorial := by
    have := (Nat.factorial_lt (by omega : 0 < i)).mpr hij
    omega
  apply Finset.mem_image.mpr
  refine ⟨u,Nat.mem_divisors.mpr ⟨⟨v,hd.symm⟩,positive.ne'⟩,?_⟩
  rw [← hd,Nat.mul_div_cancel_left _ hu]
  exact hn.symm

private theorem candidates_card (i j : ℕ) :
    (factorCandidates i j).card ≤ (j.factorial-i.factorial).divisors.card :=
  Finset.card_image_le

/-- The number of integers in `[0,X]` having two distinct representations
with indices at most `K` is at most the sum of the divisor counts of the
positive differences `j!-i!`. -/
theorem rarity_bounded_indices (X K : ℕ) :
    ((Finset.range (X+1)).filter fun n => 1 < (indices n ∩ Finset.Icc 1 K).card).card ≤
      ∑ p ∈ indexPairs K, (p.2.factorial - p.1.factorial).divisors.card := by
  let covers := fun p : ℕ × ℕ => factorCandidates p.1 p.2
  have subset : ((Finset.range (X+1)).filter fun n => 1 < (indices n ∩ Finset.Icc 1 K).card)
      ⊆ (indexPairs K).biUnion covers := by
    intro n hn
    obtain ⟨i,hi,j,hj,hnj⟩ := Finset.one_lt_card.mp (Finset.mem_filter.mp hn).2
    have enroll {i j : ℕ} (hi : i ∈ indices n ∩ Finset.Icc 1 K)
        (hj : j ∈ indices n ∩ Finset.Icc 1 K) (lt : i < j) : n ∈ (indexPairs K).biUnion covers := by
      obtain ⟨hip,hib⟩ := Finset.mem_inter.mp hi
      obtain ⟨hjp,hjb⟩ := Finset.mem_inter.mp hj
      exact Finset.mem_biUnion.mpr ⟨(i,j), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hib,hjb⟩,lt⟩,
        mem_candidates hip hjp lt⟩
    rcases Nat.lt_or_gt_of_ne hnj with h | h
    · exact enroll hi hj h
    · exact enroll hj hi h
  exact (Finset.card_le_card subset).trans <| Finset.card_biUnion_le.trans
    (Finset.sum_le_sum fun p _ => candidates_card p.1 p.2)

/-- If `(K+1)!` exceeds the search limit, the bound counts all integers
having at least two representations, without any restriction on indices. -/
theorem rarity (X K : ℕ) (hX : X < (K+1).factorial) :
    ((Finset.range (X+1)).filter fun n => 1 < (reps n).card).card ≤
      ∑ p ∈ indexPairs K, (p.2.factorial - p.1.factorial).divisors.card := by
  apply le_trans (Finset.card_le_card ?_) (rarity_bounded_indices X K)
  intro n hn
  obtain ⟨hnX,hc⟩ := Finset.mem_filter.mp hn
  refine Finset.mem_filter.mpr ⟨hnX,?_⟩
  have all : indices n ⊆ Finset.Icc 1 K := by
    intro i hi
    obtain ⟨hip,x,hx⟩ := mem_indices.mp hi
    refine Finset.mem_Icc.mpr ⟨hip,?_⟩
    by_contra! ho
    have := Nat.factorial_le (show K+1 ≤ i by omega)
    have := Finset.mem_range.mp hnX
    omega
  simpa only [Finset.inter_eq_left.mpr all,card_indices] using hc

end SquarePlusFactorial
