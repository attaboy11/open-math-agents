import CheckerBits

/-! The exact neighboring mask enumeration used by the row and column folds. -/
namespace CutIncidence.MaskCode
open Finset

theorem enc_insert {i : ℕ} {S : Finset ℕ} (h : i∉S) : enc (insert i S)=enc S+2^i := by
  simp [enc,Finset.sum_insert h,Nat.add_comm]

theorem dec_complement {k m : ℕ} (hm : m<2^k) : dec (2^k-1-m)=range k \ dec m := by
  ext i
  rw [mem_dec, show 2^k-1-m=2^k-(m+1) by omega, Nat.testBit_two_pow_sub_succ hm]
  simp [mem_dec]

theorem foldBits_delete_sum {α β : Type} [AddCommMonoid β]
    {k : ℕ} {S : Finset ℕ} (hs : S ⊆ range k)
    (f : ℕ → α → α) (obs : α → β) (w : ℕ → β)
    (h : ∀ b a, obs (f b a)=obs a + w (enc S-b)) (a : α) :
    obs (Check21.foldBits f k (enc S) 1 a) = obs a + ∑ i ∈ S, w (enc (S.erase i)) := by
  rw [foldBits_occupied_sum f obs (fun b => w (enc S-b)) h ((enc_lt_iff_subset _ _).mpr hs),dec_enc]
  congr 1
  exact Finset.sum_congr rfl (fun i hi => congrArg w (enc_erase hi).symm)

theorem foldBits_insert_sum {α β : Type} [AddCommMonoid β]
    {k : ℕ} {S : Finset ℕ} (hs : S ⊆ range k)
    (f : ℕ → α → α) (obs : α → β) (w : ℕ → β)
    (h : ∀ b a, obs (f b a)=obs a + w (enc S+b)) (a : α) :
    obs (Check21.foldBits f k (2^k-1-enc S) 1 a) =
      obs a + ∑ i ∈ range k \ S, w (enc (insert i S)) := by
  have hm := (enc_lt_iff_subset _ _).mpr hs
  have hb : 2^k-1-enc S<2^k := by omega
  rw [foldBits_occupied_sum f obs (fun b => w (enc S+b)) h hb,dec_complement hm,dec_enc]
  congr 1
  exact Finset.sum_congr rfl (fun i hi => congrArg w (enc_insert (Finset.mem_sdiff.mp hi).2).symm)

/-- A nonincreasing observable can only fall while traversing the bits. -/
theorem foldBits_le_start {α β : Type} [Preorder β] (f : ℕ → α → α) (obs : α → β)
    (h : ∀ b a, obs (f b a) ≤ obs a) (k m s : ℕ) (a : α) :
    obs (Check21.foldBits f k m s a) ≤ obs a := by
  induction k generalizing m s a with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Check21.foldBits]
    by_cases hz : m=0
    · simp [hz]
    · simp only [beq_iff_eq, hz, if_false]
      apply (ih _ _ _).trans
      split_ifs <;> first | exact h _ _ | exact le_rfl

/-- In particular, the running minimum in `checkRow` is a lower bound for every visited entry. -/
theorem foldBits_le_each {α β : Type} [Preorder β] (f : ℕ → α → α) (obs : α → β)
    (w : ℕ → β) (h : ∀ b a, obs (f b a) ≤ obs a) (hcap : ∀ b a, obs (f b a) ≤ w b)
    {k m i : ℕ} (hi : i<k) (hb : m.testBit i=true) (s : ℕ) (a : α) :
    obs (Check21.foldBits f k m s a) ≤ w (s*2^i) := by
  induction k generalizing m i s a with
  | zero => omega
  | succ k ih =>
    have hz : m≠0 := by rintro rfl; simp at hb
    rw [Check21.foldBits, if_neg (by simpa using hz)]
    cases i with
    | zero =>
      have hpar := Nat.mod_two_eq_one_iff_testBit_zero.mpr hb
      simp only [hpar,beq_self_eq_true,if_true,pow_zero,Nat.mul_one]
      exact (foldBits_le_start f obs h _ _ _ _).trans (hcap _ _)
    | succ i =>
      rw [Nat.testBit_succ] at hb
      simpa [pow_succ',Nat.mul_assoc] using ih (by omega : i<k) hb (s*2) _

end CutIncidence.MaskCode
