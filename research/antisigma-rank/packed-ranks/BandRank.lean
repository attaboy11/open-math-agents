import BandMask
import RankedCensus

namespace AntisigmaPacked
open OMA.S_oeis_a231364 ArithmeticFunction AntisigmaCensus
def laneFlag (i : ℕ) : ℕ := 1 <<< (32*i+31)
private theorem lane_test (i j : ℕ) : (laneFlag i).testBit j = decide (32*i+31=j) := by
  rw [laneFlag, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
def flags (a b c d e f : ℕ) := laneFlag a ||| laneFlag b ||| laneFlag c ||| laneFlag d ||| laneFlag e ||| laneFlag f
abbrev knownStarts := flags 0 1 5 8585 16119 29886159

private theorem six_bits {i a b c d e f : ℕ}
    (hi : (flags a b c d e f).testBit (32*i+31) = true) :
    i=a ∨ i=b ∨ i=c ∨ i=d ∨ i=e ∨ i=f := by
  simp only [flags, Nat.testBit_or, lane_test, Bool.or_eq_true, decide_eq_true_eq] at hi
  omega

private theorem knownStarts_bit {i : ℕ} (hi : knownStarts.testBit (32*i+31) = true) :
    i=0 ∨ i=1 ∨ i=5 ∨ i=8585 ∨ i=16119 ∨ i=29886159 :=
  six_bits (a:=0) (b:=1) (c:=5) (d:=8585) (e:=16119) (f:=29886159) hi

theorem both_from_packed {s : ℕ} (hs : s = pack (29886161+4) (sigma 1))
    (h1 : bandMask 29886161 1 s = knownStarts)
    (h2 : bandMask 29886161 2 s = laneFlag 0)
    (h3 : bandMask 29886161 3 s = 0)
    (h4 : bandMask 29886161 4 s = 0) :
    OMA.R_oeis_a231364_R1.H1 ∧ OMA.R_oeis_a231364_R1.H2 := by
  subst s
  apply both_from_census
  intro n hn hp
  obtain ⟨pos,k,hk,kpos,other,eqv⟩ := (P_iff_four_neighborhood hn).mp hp
  obtain ⟨kl,ku⟩ := Finset.mem_Icc.mp hk
  have pair {a d : ℕ} (ha : 0<a) (hb : a≤29886160) (hd : 0<d ∧ d≤4)
      (hit : antisigma (a+d) = antisigma a) : a ∈ hits ∧ a+d ∈ hits := by
    have bit := sigma_band_bit (i:=a) (d:=d) (by omega) ha hd.2
    simp only [hit, decide_true] at bit
    have cases : d=1 ∨ d=2 ∨ d=3 ∨ d=4 := by omega
    rcases cases with rfl|rfl|rfl|rfl
    · rw [h1] at bit
      have := knownStarts_bit bit
      simp only [hits, Finset.mem_insert, Finset.mem_singleton]
      omega
    · rw [h2] at bit
      simp only [lane_test, decide_eq_true_eq] at bit
      omega
    · simp [h3] at bit
    · simp [h4] at bit
  by_cases h : n < k
  · exact (pair (a:=n) (d:=k-n) pos hn (by omega) (by simpa [Nat.add_sub_of_le h.le] using eqv)).1
  · have kn : k ≤ n := by omega
    have add : k+(n-k) = n := by omega
    have pp := pair (a:=k) (d:=n-k) kpos (by omega) (by omega) (by rw [add]; exact eqv.symm)
    simpa [add] using pp.2

#print axioms both_from_packed
end AntisigmaPacked
