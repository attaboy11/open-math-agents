import EulerFinal
import MaskAdapter
namespace PackedAntisigma
open AntisigmaPacked AntisigmaCensus OMA.S_oeis_a231364 ArithmeticFunction
private theorem origin (s : List ℕ) (acc i : ℕ) :
    (s.foldl (fun a j => a ||| (1 <<< (32*j+31))) acc).testBit (32*i+31) = true →
    acc.testBit (32*i+31)=true ∨ i∈s := by
  induction s generalizing acc with
  | nil => simp
  | cons a s ih =>
    intro found
    rcases ih _ found with h|h
    · simp only [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow,
        Bool.or_eq_true,decide_eq_true_eq] at h
      rcases h with h|h
      · exact Or.inl h
      · exact Or.inr (List.mem_cons.mpr (Or.inl (by omega)))
    · exact Or.inr (List.mem_cons_of_mem _ h)

private theorem expected_targets {i N : ℕ} (h : (expected1 N).testBit (32*i+31)=true) :
    i=0 ∨ i=1 ∨ i=5 ∨ i=8585 ∨ i=16119 ∨ i=29886159 := by
  rcases origin _ _ _ h with h|h
  · simp at h
  · have hh := (List.mem_filter.mp h).1
    simpa using hh

theorem prefix_bit {l i d : ℕ} (bound : l≤29886161) (hi : i < l) (hn : 0 < i) (hd : d ≤ 4) :
    (bandMask l d (pack (l+4) (sigma 1))).testBit (32*i+31) =
    decide (antisigma (i+d) = antisigma i) := by
  have sb {j : ℕ} (hj : j < l+4) : sigma 1 j ≤ 179317000 := by
    by_cases zero : j = 0
    · simp [zero]
    have h := AntisigmaSearch.sigmaPrimorialBound (k:=j) (by omega) (by omega)
    rw [← sigma_one_apply] at h
    omega
  rw [band_bit (sigma 1) hd hi]
  · exact decide_eq_decide.mpr (same_iff hn).symm
  · intro j hj
    have := sb hj
    change _ < 2147483648
    omega
  · intro j hj
    have := sb (j:=j) (by omega)
    have bd1 := Nat.mul_le_mul_left j hd
    have bd2 := Nat.mul_le_mul hd (show d+1 ≤ 5 by omega)
    change _ < 2147483648
    omega


theorem prefix_from_checked {N h : ℕ} (hnmax : N≤29886160) (coverage : N+4 < pm (2^h+1))
    (checked : check N h=true) {n : ℕ} (hn : n≤N) : P n ↔ n∈hits := by
  refine ⟨?_,registered_hits⟩
  intro hp
  have ss : packedSigma N h=pack ((N+1)+4) (sigma 1) := by
    convert packedSigma_correct N h hnmax coverage using 1 <;> omega
  simp only [check, Bool.and_eq_true, beq_iff_eq] at checked
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := checked
  obtain ⟨pos,k,hk,kpos,other,eqv⟩ := (P_iff_four_neighborhood (n:=n) (by omega)).mp hp
  obtain ⟨kl,ku⟩ := Finset.mem_Icc.mp hk
  have pair {a d : ℕ} (ha : 0<a) (hb : a≤N) (hd : 0<d ∧ d≤4)
      (hit : antisigma (a+d) = antisigma a) : a ∈ hits ∧ a+d ∈ hits := by
    have bit := prefix_bit (l:=N+1) (by omega) (i:=a) (d:=d) (by omega) ha hd.2
    simp only [hit, decide_true] at bit
    have cases : d=1 ∨ d=2 ∨ d=3 ∨ d=4 := by omega
    rcases cases with rfl|rfl|rfl|rfl
    · rw [←ss,←matchMask_eq_bandMask,h1] at bit
      have := expected_targets bit
      simp only [hits, Finset.mem_insert, Finset.mem_singleton]
      omega
    · rw [←ss,←matchMask_eq_bandMask,h2] at bit
      simp only [Nat.shiftLeft_eq, Nat.one_mul,Nat.testBit_two_pow,decide_eq_true_eq] at bit
      omega
    · rw [←ss,←matchMask_eq_bandMask,h3] at bit
      simp at bit
    · rw [←ss,←matchMask_eq_bandMask,h4] at bit
      simp at bit
  by_cases h : n < k
  · exact (pair (a:=n) (d:=k-n) pos hn (by omega) (by simpa [Nat.add_sub_of_le h.le] using eqv)).1
  · have kn : k ≤ n := by omega
    have add : k+(n-k) = n := by omega
    have pp := pair (a:=k) (d:=n-k) kpos (by omega) (by omega) (by rw [add]; exact eqv.symm)
    simpa [add] using pp.2

#print axioms prefix_from_checked
end PackedAntisigma
