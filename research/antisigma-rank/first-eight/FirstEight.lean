import WindowMask
import BenchPrefixRequested

namespace AntisigmaPacked
open OMA.S_oeis_a231364 AntisigmaCensus Finset
def firstFlags := laneFlag 0 ||| laneFlag 4 ||| laneFlag 8584 ||| laneFlag 16118

private theorem four_flags {i a b c d : ℕ}
    (flag : (laneFlag a ||| laneFlag b ||| laneFlag c ||| laneFlag d).testBit (32*i+31)=true) :
    i=a ∨ i=b ∨ i=c ∨ i=d := by
  simp only [laneFlag, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_or, Nat.testBit_two_pow,
    Bool.or_eq_true, decide_eq_true_eq] at flag
  omega

private theorem extract_window {base l Q h m1 m2 m3 m4 : ℕ}
    (checked : LocalCompute.blockMaskTest base l Q h m1 m2 m3 m4 = true) :
    let s := LocalCompute.tree base (base+l+3) Q 1 h
    LocalCompute.offsetMask base l s 1 = m1 ∧ LocalCompute.offsetMask base l s 2 = m2 ∧
    LocalCompute.offsetMask base l s 3 = m3 ∧ LocalCompute.offsetMask base l s 4 = m4 := by
  simp only [LocalCompute.blockMaskTest, Bool.and_eq_true, beq_iff_eq] at checked
  exact ⟨checked.1.1.1, checked.1.1.2, checked.1.2, checked.2⟩

private theorem first_upper {lo hi : ℕ} (pos : 0<lo) (endBound : lo≤16120)
    (inc : lo < hi) (short : hi≤lo+4) (eqv : antisigma hi=antisigma lo) : lo∈hits ∧ hi∈hits := by
  let i := lo-1
  let d := hi-lo
  have ei : 1+i=lo := by dsimp [i]; omega
  have ed : lo+d=hi := by dsimp [d]; omega
  have bit := window_tree_bit (base:=1) (l:=16120) (i:=i) (d:=d) (Q:=127) (h:=7)
    (by decide) (by decide) (by decide) (by decide) (by omega) (by omega)
  rw [ei,ed] at bit
  simp only [eqv,decide_true] at bit
  have ⟨m1,m2,m3,m4⟩ := extract_window antisigma_prefix_16120
  have enc : ((1 <<< (32*0+31))+(1 <<< (32*4+31))+(1 <<< (32*8584+31))+(1 <<< (32*16118+31)) : ℕ) =
      firstFlags := by decide +kernel
  have cases : d=1 ∨ d=2 ∨ d=3 ∨ d=4 := by omega
  rcases cases with e|e|e|e
  · rw [e,m1,enc] at bit
    have := four_flags (a:=0) (b:=4) (c:=8584) (d:=16118) bit
    simp only [hits,mem_insert,mem_singleton]
    omega
  · simp only [e,m2,Nat.zero_testBit] at bit; contradiction
  · simp only [e,m3,Nat.zero_testBit] at bit; contradiction
  · simp only [e,m4,Nat.zero_testBit] at bit; contradiction

theorem first_eight_census {n : ℕ} (bound : n≤16120) : P n ↔ n∈hits := by
  refine ⟨?_,registered_hits⟩
  intro hp
  obtain ⟨pos,k,hk,kpos,other,eqv⟩ := (P_iff_four_neighborhood (n:=n) (by omega)).mp hp
  obtain ⟨kl,ku⟩ := mem_Icc.mp hk
  rcases lt_or_gt_of_ne other with less|more
  · exact (first_upper kpos (by omega) less (by omega) eqv.symm).2
  · exact (first_upper pos bound more ku eqv).1

private theorem rank_at {v r : ℕ} (hv : v≤16120) (mem : v∈hits)
    (count : (hits.filter (· <v)).card = r) : Nat.nth P r=v := by
  classical
  have ct : @Nat.count P (Classical.decPred P) v = (hits.filter (· <v)).card := by
    rw [Nat.count_eq_card_filter_range]
    apply congrArg card
    ext i
    simp only [mem_filter,mem_range]
    constructor
    · rintro ⟨hi,hp⟩
      exact ⟨(first_eight_census (by omega)).mp hp,hi⟩
    · rintro ⟨hi,lt⟩
      exact ⟨lt,registered_hits hi⟩
  rw [← count, ← ct]
  exact Nat.nth_count (registered_hits mem)

theorem first_eight :
    Nat.nth P 0=1 ∧ Nat.nth P 1=2 ∧ Nat.nth P 2=5 ∧ Nat.nth P 3=6 ∧
    Nat.nth P 4=8585 ∧ Nat.nth P 5=8586 ∧ Nat.nth P 6=16119 ∧ Nat.nth P 7=16120 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals apply rank_at <;> decide +kernel

#print axioms first_eight
end AntisigmaPacked
