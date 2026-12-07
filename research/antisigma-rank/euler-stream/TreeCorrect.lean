import PackedCompute
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-! Exact signed Euler and negative-Euler-derivative evaluations for a balanced pentagonal block. -/
namespace PackedAntisigma
open Finset

private theorem treePmMono : Monotone pm := by
  intro a b hab
  unfold pm
  exact Nat.div_le_div_right (Nat.mul_le_mul hab (by omega))

private theorem treePmLePp (k : ℕ) : pm k ≤ pp k := by
  unfold pm pp
  exact Nat.div_le_div_right (Nat.mul_le_mul_left _ (by omega))

def jetValue (t : Jet) (e : ℕ) : ℤ := ((t.pos:ℤ) - t.neg) * (B:ℤ)^e
def jetDerivative (t : Jet) (e : ℕ) : ℤ := ((t.derPos:ℤ) - t.derNeg) * (B:ℤ)^e
def paritySign (k : ℕ) : ℤ := if k%2=0 then 1 else -1
def boundedPower (N d : ℕ) : ℤ := if d≤N then (B:ℤ)^d else 0
def eulerTerm (N k : ℕ) : ℤ := paritySign k * (boundedPower N (pm k) + boundedPower N (pp k))
def derivTerm (N k : ℕ) : ℤ := -paritySign k *
  ((pm k:ℤ)*boundedPower N (pm k) + (pp k:ℤ)*boundedPower N (pp k))

private theorem shifted (x u v : ℕ) (h : u ≤ v) :
    ((x <<< (32*(v-u)) : ℕ) : ℤ) * (B:ℤ)^u = (x:ℤ)*(B:ℤ)^v := by
  simp only [Nat.shiftLeft_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have he : (2:ℤ) ^ (32*(v-u)) = (B:ℤ)^(v-u) := by
    simp [B, pow_mul]
  rw [he, mul_assoc, ← pow_add, Nat.sub_add_cancel h]

private theorem join_values (l r : Jet) (u v : ℕ) (h : u≤v) :
    jetValue (join l r (32*(v-u))) u = jetValue l u + jetValue r v ∧
    jetDerivative (join l r (32*(v-u))) u = jetDerivative l u + jetDerivative r v := by
  simp only [jetValue,jetDerivative,join,Nat.cast_add,sub_mul,add_mul,shifted _ _ _ h]
  constructor <;> ring

private theorem leaf_values (N k : ℕ) :
    jetValue (leaf N k) (pm k) = eulerTerm N k ∧
    jetDerivative (leaf N k) (pm k) = derivTerm N k := by
  by_cases hpm : N < pm k
  · have hpp : ¬pp k ≤ N := by have := treePmLePp k; omega
    simp [leaf,hpm,jetValue,jetDerivative,eulerTerm,derivTerm,boundedPower,not_le.mpr hpm,hpp]
  have hm : pm k ≤ N := by omega
  have hs := shifted 1 (pm k) (pp k) (treePmLePp k)
  simp at hs
  by_cases hpp : pp k ≤ N <;> by_cases even : k%2=0 <;>
    simp [leaf,hpm,hpp,even,jetValue,jetDerivative,eulerTerm,derivTerm,paritySign,
      boundedPower,hm,add_mul,mul_assoc,hs]


theorem tree_values (N k h : ℕ) :
    jetValue (tree N k h) (pm k) = ∑ i ∈ Ico k (k+2^h), eulerTerm N i ∧
    jetDerivative (tree N k h) (pm k) = ∑ i ∈ Ico k (k+2^h), derivTerm N i := by
  induction h generalizing k with
  | zero => simpa [tree, Nat.Ico_succ_singleton] using leaf_values N k
  | succ h ih =>
    let j := k+2^h
    have kj : k ≤ j := Nat.le_add_right _ _
    have last : j+2^h = k+2^(h+1) := by dsimp [j]; rw [pow_succ]; omega
    by_cases skip : N < pm k
    · have allZero : ∀ i ∈ Ico k (k+2^(h+1)), eulerTerm N i = 0 ∧ derivTerm N i = 0 := by
        intro i hi
        have hmi := treePmMono (mem_Ico.mp hi).1
        have hp := treePmLePp i
        have hm : ¬pm i ≤ N := by omega
        have hq : ¬pp i ≤ N := by omega
        simp [eulerTerm,derivTerm,boundedPower,hm,hq]
      have e := Finset.sum_eq_zero fun i hi => (allZero i hi).1
      have d := Finset.sum_eq_zero fun i hi => (allZero i hi).2
      simpa [tree,skip,jetValue,jetDerivative] using And.intro e.symm d.symm
    · have je := join_values (tree N k h) (tree N j h) (pm k) (pm j) (treePmMono kj)
      have left := ih k
      have right := ih j
      rw [left.1,right.1,left.2,right.2,last] at je
      have end_le : j ≤ k+2^(h+1) := by omega
      rw [Finset.sum_Ico_consecutive (eulerTerm N) kj end_le,
          Finset.sum_Ico_consecutive (derivTerm N) kj end_le] at je
      simpa only [tree, if_neg skip, j] using je
#print axioms tree_values

end PackedAntisigma
