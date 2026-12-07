import NumericMask
import Check21

/-! The executable's bounded scans count or visit exactly the occupied bit positions. -/
namespace CutIncidence.MaskCode
open Finset

theorem dec_eq_filter {m k : ℕ} (hm : m<2^k) : dec m = (range k).filter (fun i => m.testBit i) := by
  have hsub : dec m ⊆ range k := (enc_lt_iff_subset _ _).mp (by simpa using hm)
  ext i
  simp only [mem_filter,mem_range,mem_dec]
  exact ⟨fun hi => ⟨mem_range.mp (hsub (mem_dec.mpr hi)),hi⟩, And.right⟩

theorem popDirect_sum (k m : ℕ) : Check21.popDirect k m =
    ∑ i ∈ range k, if m.testBit i then 1 else 0 := by
  induction k generalizing m with
  | zero => simp [Check21.popDirect]
  | succ k ih =>
    rw [Check21.popDirect,Finset.sum_range_succ',ih]
    simp only [Nat.testBit_succ,Nat.testBit_zero]
    by_cases hp : m%2=1
    · simp [hp,Nat.add_comm]
    · have hz : m%2=0 := by omega
      simp [hz]

theorem popDirect_eq {k m : ℕ} (hm : m<2^k) : Check21.popDirect k m=popcount m := by
  rw [popDirect_sum, ← card_dec, dec_eq_filter hm, Finset.card_filter]

theorem popDirect_mod (k m : ℕ) : Check21.popDirect k (m%2^k) = Check21.popDirect k m := by
  rw [popDirect_sum,popDirect_sum]
  apply Finset.sum_congr rfl
  intro i hi
  simp [Nat.testBit_mod_two_pow,Finset.mem_range.mp hi]

private theorem popDirect_add (k l m : ℕ) :
    Check21.popDirect (k+l) m = Check21.popDirect k m + Check21.popDirect l (m / 2^k) := by
  induction k generalizing m with
  | zero => simp [Check21.popDirect]
  | succ k ih =>
    rw [Nat.succ_add,Check21.popDirect,Check21.popDirect,ih]
    simp [Nat.div_div_eq_div_mul,pow_succ',Nat.add_assoc]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem pop_small : ∀ m : Fin 1024, Check21.pop m.val=Check21.popDirect 10 m.val := by decide +kernel

theorem checker_count {m : ℕ} (hm : m<2^20) : Check21.count m=popcount m := by
  have hi : m >>> 10 < 1024 := by rw [Nat.shiftRight_eq_div_pow]; omega
  have hlo : m%1024 < 1024 := Nat.mod_lt _ (by decide)
  rw [Check21.count,pop_small ⟨_,hi⟩,pop_small ⟨_,hlo⟩, ← popDirect_eq hm]
  change Check21.popDirect 10 (m >>> 10) + Check21.popDirect 10 (m%2^10) = Check21.popDirect (10+10) m
  rw [popDirect_mod,popDirect_add,Nat.shiftRight_eq_div_pow,Nat.add_comm]

/-- Any additive observable of `foldBits` equals the sum of its increments over inspected occupied bits. -/
theorem foldBits_sum {α β : Type} [AddCommMonoid β]
    (f : ℕ → α → α) (obs : α → β) (w : ℕ → β) (h : ∀ b a, obs (f b a)=obs a+w b)
    (k m s : ℕ) (a : α) : obs (Check21.foldBits f k m s a) =
      obs a + ∑ i ∈ range k, if m.testBit i then w (s*2^i) else 0 := by
  induction k generalizing m s a with
  | zero => simp [Check21.foldBits]
  | succ k ih =>
    by_cases hm : m=0
    · subst m; simp [Check21.foldBits]
    rw [Check21.foldBits,if_neg (by simpa using hm), ih,Finset.sum_range_succ']
    simp only [Nat.testBit_succ,pow_succ',Nat.mul_assoc,Nat.testBit_zero,pow_zero,Nat.mul_one]
    by_cases hpar : m%2=1 <;> simp [hpar,h,add_comm,add_assoc]

/-- Actual powers handed to the callback are `2^i`, with each set position visited once. -/
theorem foldBits_occupied_sum {α β : Type} [AddCommMonoid β]
    (f : ℕ → α → α) (obs : α → β) (w : ℕ → β) (h : ∀ b a, obs (f b a)=obs a+w b)
    {k m : ℕ} (hm : m<2^k) (a : α) : obs (Check21.foldBits f k m 1 a) =
      obs a + ∑ i ∈ dec m, w (2^i) := by
  rw [foldBits_sum f obs w h, dec_eq_filter hm,Finset.sum_filter]
  simp

end CutIncidence.MaskCode
