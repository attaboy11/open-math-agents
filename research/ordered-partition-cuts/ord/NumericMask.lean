import BooleanLevelEquiv
import Mathlib.Combinatorics.Colex

/-! Integer bit masks of ordered compositions. The unbounded encoding is Mathlib's inverse bit-index equivalence. -/
namespace CutIncidence.MaskCode

/-- The integer used by `sum(1 << i for i in cut_positions)`. -/
def enc (S : Finset ℕ) : ℕ := ∑ i ∈ S, 2^i

/-- Set of occupied bits of a natural number. -/
def dec (m : ℕ) : Finset ℕ := m.bitIndices.toFinset

@[simp] theorem dec_enc (S : Finset ℕ) : dec (enc S)=S := Finset.toFinset_bitIndices_sum_two_pow S
@[simp] theorem enc_dec (m : ℕ) : enc (dec m)=m := Finset.sum_toFinset_bitIndices_two_pow m

@[simp] theorem mem_dec {m i : ℕ} : i ∈ dec m ↔ m.testBit i=true := by simp [dec]

theorem bit_enc (S : Finset ℕ) (i : ℕ) : (enc S).testBit i=true ↔ i∈S := by
  rw [← mem_dec,dec_enc]

/-- Bit `i` is the interior boundary at coordinate `i+1`. -/
theorem testBit_parts (L : List ℕ) (i : ℕ) : (enc (mask L)).testBit i=true ↔ i+1 ∈ cuts L :=
  (bit_enc _ _).trans mem_mask

theorem enc_injective : Function.Injective enc := fun S T h => by simpa using congrArg dec h

theorem enc_erase {S : Finset ℕ} {i : ℕ} (h : i ∈ S) : enc (S.erase i) = enc S - 2^i := by
  have eqsum := Finset.sum_erase_add _ (fun j => (2:ℕ)^j) h
  change enc (S.erase i) + 2^i = enc S at eqsum
  omega

theorem enc_erase_xor {S : Finset ℕ} {i : ℕ} (hi : i ∈ S) :
    enc (S.erase i) = (enc S) ^^^ (1 <<< i) := by
  apply Nat.eq_of_testBit_eq
  intro j
  apply Bool.eq_iff_iff.mpr
  rw [bit_enc, Nat.testBit_xor, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
  by_cases h : j=i
  · subst j
    simp [bit_enc S i |>.mpr hi]
  · simp [h,Ne.symm h,bit_enc]

/-- Every numeric code is in the `g`-bit range precisely when its set uses positions below `g`. -/
theorem enc_lt_iff_subset (S : Finset ℕ) (g : ℕ) : enc S < 2^g ↔ S ⊆ Finset.range g := by
  constructor
  · intro h i hi
    apply Finset.mem_range.mpr
    have hpow := Nat.ge_two_pow_of_testBit ((bit_enc S i).mpr hi)
    by_contra! hgi
    have := Nat.pow_le_pow_right (by decide : 0<2) hgi
    omega
  · exact fun h => Nat.geomSum_lt (by decide) (fun _ hi => Finset.mem_range.mp (h hi))

/-- The number of occupied binary digits. -/
def popcount (m : ℕ) : ℕ := m.bitIndices.length

@[simp] theorem card_dec (m : ℕ) : (dec m).card=popcount m := List.toFinset_card_of_nodup Nat.bitIndices_nodup

@[simp] theorem popcount_enc (S : Finset ℕ) : popcount (enc S)=S.card := by rw [← card_dec,dec_enc]

/-- The fixed-rank subsets are exactly the fixed-popcount integers below `2^g`. -/
def numericLevelEquiv (g k : ℕ) :
    ↥((Finset.range g).powersetCard k) ≃ {m : ℕ // m<2^g ∧ popcount m=k} where
  toFun S := ⟨enc S.val,(enc_lt_iff_subset _ _).mpr (Finset.mem_powersetCard.mp S.property).1,
    (popcount_enc _).trans (Finset.mem_powersetCard.mp S.property).2⟩
  invFun m := ⟨dec m.val, Finset.mem_powersetCard.mpr ⟨(enc_lt_iff_subset _ _).mp (by simpa using m.property.1),
    (card_dec _).trans m.property.2⟩⟩
  left_inv S := Subtype.ext (dec_enc _)
  right_inv m := Subtype.ext (enc_dec _)

noncomputable def partsNumericEquiv (n k : ℕ) (hn : 0<n) (hk : 0<k) :
    PositiveParts n k ≃ {m : ℕ // m<2^(n-1) ∧ popcount m=k-1} :=
  (levelEquiv n k hn hk).trans (numericLevelEquiv (n-1) (k-1))

/-- A fine code goes to its coarse neighbor by XOR with the single occupied bit. -/
theorem merge_iff_xor (A B : List ℕ) (hA : ∀ a ∈ A, 0<a) (hB : ∀ b ∈ B, 0<b) (ht : A.sum=B.sum) :
    (∃ (L R : List ℕ) (a b : ℕ), A=L++a::b::R ∧ B=L++(a+b)::R) ↔
      ∃ i : ℕ, (enc (mask A)).testBit i=true ∧ enc (mask B)=enc (mask A) ^^^ (1 <<< i) := by
  rw [merge_iff_mask A B hA hB ht]
  constructor
  · rintro ⟨i,hi,h⟩
    exact ⟨i,(bit_enc _ _).mpr hi,(congrArg enc h).trans (enc_erase_xor hi)⟩
  · rintro ⟨i,hi,h⟩
    have hm := (bit_enc _ _).mp hi
    exact ⟨i,hm,enc_injective (h.trans (enc_erase_xor hm).symm)⟩

end CutIncidence.MaskCode
