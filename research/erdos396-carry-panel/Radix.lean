import Mathlib

/-! Exact counts of truncated bad offsets on one complete radix period. -/

namespace CarryResidues

/-- Prepend one of the low digits from 0 through `k` to each allowed quotient. -/
def prepend (p k : ℕ) (S : Finset ℕ) : Finset ℕ :=
  ((Finset.range (k + 1)) ×ˢ S).image fun z => z.1 + p * z.2

theorem mem_prepend {p k n : ℕ} {S : Finset ℕ} (hk : k < p) :
    n ∈ prepend p k S ↔ n % p ≤ k ∧ n / p ∈ S := by
  have hp : 0 < p := by omega
  constructor
  · intro h
    obtain ⟨⟨i,c⟩, hic, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hi,hc⟩ := Finset.mem_product.mp hic
    have hil : i ≤ k := by simpa using hi
    have hip : i < p := by omega
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hip, Nat.add_mul_div_left _ _ hp,
      Nat.div_eq_of_lt hip] using And.intro hil hc
  · rintro ⟨hi,hc⟩
    apply Finset.mem_image.mpr
    exact ⟨(n % p, n / p), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), hc⟩,
      Nat.mod_add_div n p⟩

theorem prepend_card (p k : ℕ) (S : Finset ℕ) (hk : k < p) :
    (prepend p k S).card = (k+1) * S.card := by
  have hp : 0 < p := by omega
  rw [prepend, Finset.card_image_of_injOn, Finset.card_product, Finset.card_range]
  rintro ⟨i,c⟩ hz ⟨j,e⟩ hw heq
  obtain ⟨hi,_⟩ := Finset.mem_product.mp hz
  obtain ⟨hj,_⟩ := Finset.mem_product.mp hw
  have hip : i < p := by have := Finset.mem_range.mp hi; omega
  have hjp : j < p := by have := Finset.mem_range.mp hj; omega
  change i+p*c=j+p*e at heq
  have hm := congrArg (· % p) heq
  have hd := congrArg (· / p) heq
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hip, Nat.mod_eq_of_lt hjp] at hm
  simp only [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hip, Nat.div_eq_of_lt hjp, zero_add] at hd
  exact Prod.ext hm hd

/-- Numbers represented by `d` base-`p` digits, each in the interval from 0 to `h`. -/
def digitBox (p h : ℕ) : ℕ → Finset ℕ
  | 0 => {0}
  | d + 1 => prepend p h (digitBox p h d)

theorem digitBox_card (p h d : ℕ) (hh : h < p) :
    (digitBox p h d).card = (h+1)^d := by
  induction d with
  | zero => simp [digitBox]
  | succ d ih => simp only [digitBox, prepend_card _ _ _ hh, ih, pow_succ']

theorem mem_digitBox {p h d n : ℕ} (hh : h < p) :
    n ∈ digitBox p h d ↔ n < p^d ∧ ∀ j < d, n / p^j % p ≤ h := by
  have hp : 0 < p := by omega
  induction d generalizing n with
  | zero => simp [digitBox]
  | succ d ih =>
    rw [digitBox, mem_prepend hh]
    have hi : n / p ∈ digitBox p h d ↔ n / p < p ^ d ∧ ∀ j < d, n / p / p ^ j % p ≤ h := by exact ih
    rw [hi, Nat.div_lt_iff_lt_mul hp, ← pow_succ]
    constructor
    · rintro ⟨hzero, hbound, hrest⟩
      refine ⟨hbound, ?_⟩
      intro j hj
      cases j with
      | zero => simpa using hzero
      | succ j =>
        simpa [Nat.div_div_eq_div_mul, pow_succ'] using hrest j (by omega)
    · rintro ⟨hbound,hall⟩
      refine ⟨by simpa using hall 0 (by omega), hbound, ?_⟩
      intro j hj
      simpa [Nat.div_div_eq_div_mul, pow_succ'] using hall (j+1) (by omega)

/-- `badOffsets p h k d` has a low digit at most `k` and `d` following digits at most `h`. -/
def badOffsets (p h k d : ℕ) : Finset ℕ := prepend p k (digitBox p h d)

theorem badOffsets_card (p h k d : ℕ) (hh : h < p) (hk : k < p) :
    (badOffsets p h k d).card = (k+1) * (h+1)^d := by
  rw [badOffsets, prepend_card _ _ _ hk, digitBox_card _ _ _ hh]

theorem mem_badOffsets {p h k d n : ℕ} (hh : h < p) (hk : k < p) :
    n ∈ badOffsets p h k d ↔
      n < p^(d+1) ∧ n % p ≤ k ∧ ∀ j < d, (n/p) / p^j % p ≤ h := by
  rw [badOffsets, mem_prepend hk, mem_digitBox hh, Nat.div_lt_iff_lt_mul (by omega), ← pow_succ]
  tauto

/-- For one prescribed residue `i`, the quotient runs through the same digit box. -/
def offsetFiber (p h d i : ℕ) : Finset ℕ := (digitBox p h d).image (fun c => i+p*c)

theorem mem_offsetFiber {p h d i n : ℕ} (hi : i < p) :
    n ∈ offsetFiber p h d i ↔ n % p = i ∧ n / p ∈ digitBox p h d := by
  constructor
  · rintro hn
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hn
    simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi,
      Nat.add_mul_div_left _ _ (show 0 < p by omega), Nat.div_eq_of_lt hi, hc]
  · rintro ⟨hm,hq⟩
    exact Finset.mem_image.mpr ⟨_,hq,by simpa [hm] using Nat.mod_add_div n p⟩

theorem offsetFiber_disjoint {p h d i j : ℕ} (hi : i < p) (hj : j < p) (hij : i ≠ j) :
    Disjoint (offsetFiber p h d i) (offsetFiber p h d j) := by
  rw [Finset.disjoint_left]
  intro n h₁ h₂
  exact hij (((mem_offsetFiber hi).mp h₁).1.symm.trans ((mem_offsetFiber hj).mp h₂).1)

theorem offsetFiber_card (p h d i : ℕ) (hh : h < p) :
    (offsetFiber p h d i).card = (h+1)^d := by
  have hp : 0 < p := by omega
  rw [offsetFiber, Finset.card_image_of_injOn, digitBox_card _ _ _ hh]
  intro x _ y _ hxy
  have h := congrArg (· / p) hxy
  simpa [Nat.add_mul_div_left _ _ hp] using h

theorem badOffsets_eq_biUnion (p h k d : ℕ) (hk : k < p) :
    badOffsets p h k d = (Finset.range (k+1)).biUnion (offsetFiber p h d) := by
  ext n
  rw [badOffsets, mem_prepend hk, Finset.mem_biUnion]
  constructor
  · rintro ⟨hi,hc⟩
    exact ⟨n%p, Finset.mem_range.mpr (by omega), (mem_offsetFiber (by omega)).mpr ⟨rfl,hc⟩⟩
  · rintro ⟨i,hi,hm⟩
    have hil := Finset.mem_range.mp hi
    obtain ⟨hmod,hquot⟩ := (mem_offsetFiber (by omega : i < p)).mp hm
    exact ⟨by omega,hquot⟩

end CarryResidues
