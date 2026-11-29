import OMAStatements.S_oeis_a108068
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.List.ProdSigma
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Data.Finset.Card

/-!
# A finite upper bound for OEIS A108068

The input counts ordered pairs of nonnegative factorial indices, including both 0! and 1!.
The cutoff from the earlier A108068 investigation reduces all n < B! to index pairs below B.
A structurally recursive sorting and run-count calculation certifies all such targets at once.
-/

namespace FactorialMultiplicity

/-- If a product of two factorials is smaller than B!, its first index is below B. -/
theorem index_lt_of_mul_eq {n B i j : ℕ} (hB : n < B.factorial)
    (eq : i.factorial * j.factorial = n) : i < B := by
  by_contra! bound
  have hmono := Nat.factorial_le bound
  have hproduct : i.factorial ≤ n := by
    rw [← eq]
    exact Nat.le_mul_of_pos_right _ (Nat.factorial_pos j)
  omega

/-- Evaluate A108068 on a smaller square whenever B! exceeds the target. -/
theorem count_with_cutoff (n B : ℕ) (hB : n < B.factorial) :
    OMA.S_oeis_a108068.a n =
      (((Finset.range (min (n + 1) B)) ×ˢ (Finset.range (min (n + 1) B))).filter
        (fun ij : ℕ × ℕ => ij.1.factorial * ij.2.factorial = n)).card := by
  unfold OMA.S_oeis_a108068.a
  apply congrArg Finset.card
  ext ⟨i, j⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, lt_min_iff]
  constructor
  · rintro ⟨⟨hi, hj⟩, eq⟩
    exact ⟨⟨⟨hi, index_lt_of_mul_eq hB eq⟩, hj,
      index_lt_of_mul_eq hB (show j.factorial * i.factorial = n by
        simpa only [Nat.mul_comm] using eq)⟩, eq⟩
  · rintro ⟨⟨⟨hi, _⟩, hj, _⟩, eq⟩
    exact ⟨⟨hi, hj⟩, eq⟩

end FactorialMultiplicity

namespace FactorialMultiplicity
open Finset

/-- Verify that the input is sorted and every run has at most six entries.
The budget counts how many occurrences of the previous value are still allowed. -/
def runCheck (prev room : Nat) : List Nat → Bool
  | [] => true
  | a::xs =>
    if a=prev then decide (0 < room) && runCheck a (room-1) xs
    else decide (prev<a) && runCheck a 5 xs

theorem runCheck_sound (xs : List Nat) (prev room n : Nat) (h : runCheck prev room xs = true) :
    xs.count n ≤ if n<prev then 0 else if n=prev then room else 6 := by
  induction xs generalizing prev room with
  | nil => simp
  | cons a xs ih =>
    by_cases ha : a=prev
    · subst a
      simp [runCheck] at h
      have hi := ih prev (room-1) h.2
      by_cases hn : n=prev
      · subst n; simp_all;omega
      · rw [List.count_cons_of_ne (Ne.symm hn)];simpa [hn] using hi
    · simp only [runCheck,if_neg ha,Bool.and_eq_true,decide_eq_true_eq] at h
      have hi := ih a 5 h.2
      by_cases hn : n=a
      · subst n; rw [List.count_cons_self];split_ifs at * <;> omega
      · rw [List.count_cons_of_ne (Ne.symm hn)];split_ifs at * <;> omega

/-- A fuelled merge with a structural recursion equation usable by the kernel. -/
def mergeFuel : Nat → List Nat → List Nat → List Nat
  | 0, xs, ys => xs ++ ys
  | _+1, [], ys => ys
  | _+1, x::xs, [] => x::xs
  | k+1, x::xs, y::ys =>
      if x≤y then x :: mergeFuel k xs (y::ys) else y :: mergeFuel k (x::xs) ys

private theorem mergeFuel_perm (fuel : Nat) (xs ys : List Nat) :
    (mergeFuel fuel xs ys).Perm (xs++ys) := by
  induction fuel generalizing xs ys with
  | zero => exact .refl _
  | succ k ih =>
    cases xs with
    | nil => simp [mergeFuel]
    | cons x xs =>
      cases ys with
      | nil => simp [mergeFuel]
      | cons y ys =>
        simp only [mergeFuel]
        split
        · exact (ih xs (y::ys)).cons x
        · exact ((ih (x::xs) ys).cons y).trans List.perm_middle.symm

/-- Split and merge with bounded recursion; the run checker independently verifies ordering. -/
def mergeTree : Nat → List Nat → List Nat
  | 0,xs => xs
  | k+1,xs =>
    if xs.length ≤ 1 then xs
    else
      let half := xs.length / 2
      mergeFuel xs.length (mergeTree k (xs.take half)) (mergeTree k (xs.drop half))

private theorem mergeTree_perm (k : Nat) (xs : List Nat) : (mergeTree k xs).Perm xs := by
  induction k generalizing xs with
  | zero => exact .refl _
  | succ k ih =>
    simp only [mergeTree]
    split
    · exact .refl _
    · apply (mergeFuel_perm _ _ _).trans
      simpa using (ih (xs.take (xs.length/2))).append (ih (xs.drop (xs.length/2)))

def pairs (B : Nat) := (List.range B).product (List.range B)
def productValue (ij : Nat × Nat) := ij.1.factorial*ij.2.factorial
def values (B : Nat) := (pairs B).map productValue
def sortedValues (B : Nat) := mergeTree 24 (values B)
def multiplicityCertificate (B : Nat) := runCheck 0 6 (sortedValues B)

theorem certificate_sound (B n : Nat) (h : multiplicityCertificate B = true) :
    ((((range B) ×ˢ (range B)).filter (fun ij => productValue ij = n))).card ≤ 6 := by
  have hf : (((range B) ×ˢ (range B)).filter (fun ij => productValue ij=n)) =
      ((pairs B).filter (fun ij => productValue ij == n)).toFinset := by
    ext ⟨a,b⟩; simp [pairs]
  rw [hf]
  have hc := (List.toFinset_card_le ((pairs B).filter (fun ij => productValue ij == n)))
  have ht : ((pairs B).filter (fun ij => productValue ij == n)).length = (values B).count n := by
    rw [values, List.count_eq_countP, List.countP_map, List.countP_eq_length_filter]; rfl
  rw [ht] at hc
  have hs : (sortedValues B).count n = (values B).count n :=
    (mergeTree_perm _ (values B)).count_eq n
  have hi := runCheck_sound (sortedValues B) 0 6 n h
  rw [hs] at hi
  split_ifs at hi <;> omega

end FactorialMultiplicity

namespace FactorialMultiplicity

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked_100 : multiplicityCertificate 100 = true := by decide +kernel

end FactorialMultiplicity

namespace FactorialMultiplicity

theorem cap_from_certificate (B n : ℕ) (limit : n < B.factorial)
    (check : multiplicityCertificate B = true) : OMA.S_oeis_a108068.a n ≤ 6 := by
  rw [count_with_cutoff n B limit]
  apply (Finset.card_le_card ?_).trans (certificate_sound B n check)
  intro ij hi
  obtain ⟨hij,eq⟩ := Finset.mem_filter.mp hi
  obtain ⟨hl,hr⟩ := Finset.mem_product.mp hij
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr ((Finset.mem_range.mp hl).trans_le (min_le_right _ _)),
    Finset.mem_range.mpr ((Finset.mem_range.mp hr).trans_le (min_le_right _ _))⟩,eq⟩

/-- Kane's proposed maximum is an upper bound on every input strictly below 100 factorial. -/
theorem bound_below_100_factorial (n : ℕ) (h : n < Nat.factorial 100) :
    OMA.S_oeis_a108068.a n ≤ 6 := cap_from_certificate 100 n h checked_100

end FactorialMultiplicity

#print axioms FactorialMultiplicity.checked_100
#print axioms FactorialMultiplicity.bound_below_100_factorial
