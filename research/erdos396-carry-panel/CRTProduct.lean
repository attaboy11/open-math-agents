import Mathlib

/-! Exact finite CRT counts under invertible affine changes of the argument. -/

namespace CarryDensityCRT

open Finset

/-- Count the preimage of a finite set under a bijection by mapping it back. -/
theorem card_filter_equiv {α β : Type*} [Fintype α] [DecidableEq β]
    (e : α ≃ β) (s : Finset β) :
    (univ.filter (fun x => e x ∈ s)).card = s.card := by
  classical
  have he : univ.filter (fun x => e x ∈ s) = s.map e.symm.toEmbedding := by
    ext x
    simp
  rw [he, card_map]

/-- Multiplying by a unit and then translating permutes the residue classes. -/
def affine {n : ℕ} (u : (ZMod n)ˣ) (a : ZMod n) : Equiv.Perm (ZMod n) :=
  u.mulLeft.trans (Equiv.addRight a)

@[simp] theorem affine_apply {n : ℕ} (u : (ZMod n)ˣ) (a x : ZMod n) :
    affine u a x = u * x + a := rfl

/-- Over one product period, simultaneous local conditions have product cardinality.
An invertible affine substitution on the global period preserves this exact identity. -/
theorem card_affine_crt {m n : ℕ} [NeZero m] [NeZero n] (coprime : m.Coprime n)
    (u : (ZMod (m * n))ˣ) (a : ZMod (m * n)) (s : Finset (ZMod m))
    (t : Finset (ZMod n)) :
    (univ.filter (fun x : ZMod (m*n) =>
      ((ZMod.chineseRemainder coprime) ((u : ZMod (m*n)) * x + a)).1 ∈ s ∧
      ((ZMod.chineseRemainder coprime) ((u : ZMod (m*n)) * x + a)).2 ∈ t)).card =
      s.card * t.card := by
  let e := (affine u a).trans (ZMod.chineseRemainder coprime).toEquiv
  simpa [e] using card_filter_equiv e (s ×ˢ t)

/-- Natural multipliers coprime to the full period give affine permutations. -/
theorem card_affine_crt_nat {m n : ℕ} [NeZero m] [NeZero n] (h : m.Coprime n)
    (M : ℕ) (hM : M.Coprime (m*n)) (a : ZMod (m*n))
    (s : Finset (ZMod m)) (t : Finset (ZMod n)) :
    (univ.filter (fun x : ZMod (m*n) =>
      ((ZMod.chineseRemainder h) ((M : ZMod (m*n)) * x + a)).1 ∈ s ∧
      ((ZMod.chineseRemainder h) ((M : ZMod (m*n)) * x + a)).2 ∈ t)).card =
      s.card * t.card := by
  simpa [ZMod.coe_unitOfCoprime] using card_affine_crt h (ZMod.unitOfCoprime M hM) a s t

/-- Canonical natural representatives enumerate a complete residue period. -/
theorem card_range_filter {n : ℕ} [NeZero n] (P : ZMod n → Prop) [DecidablePred P] :
    ((range n).filter (fun i : ℕ => P i)).card = (univ.filter P).card := by
  apply card_bij' (fun (i : ℕ) _ => (i : ZMod n)) (fun (z : ZMod n) _ => z.val)
  · intro i hi
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩
  · intro z hz
    exact mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _), by simpa using (mem_filter.mp hz).2⟩
  · intro i hi
    exact ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp hi).1)
  · exact fun z _ => ZMod.natCast_zmod_val z

/-- A set of natural residues has its original cardinality inside the residue ring. -/
theorem card_filter_val {n : ℕ} [NeZero n] (s : Finset ℕ) (hs : s ⊆ range n) :
    (univ.filter (fun z : ZMod n => z.val ∈ s)).card = s.card := by
  apply card_bij' (fun (z : ZMod n) _ => z.val) (fun (i : ℕ) _ => (i : ZMod n))
  · exact fun _ hz => (mem_filter.mp hz).2
  · intro i hi
    exact mem_filter.mpr ⟨mem_univ _, by rwa [ZMod.val_natCast_of_lt (mem_range.mp (hs hi))]⟩
  · exact fun z _ => ZMod.natCast_zmod_val z
  · exact fun _ hi => ZMod.val_natCast_of_lt (mem_range.mp (hs hi))

/-- Natural formulation, with actual remainder tests on `range (m*n)`. -/
theorem card_affine_range {m n : ℕ} [NeZero m] [NeZero n] (h : m.Coprime n)
    (M A : ℕ) (hM : M.Coprime (m*n)) (s t : Finset ℕ)
    (hs : s ⊆ range m) (ht : t ⊆ range n) :
    ((range (m*n)).filter (fun i =>
      (M*i+A)%m ∈ s ∧ (M*i+A)%n ∈ t)).card = s.card * t.card := by
  let P (x : ZMod (m*n)) : Prop :=
    ((ZMod.chineseRemainder h) (M*x+A)).1.val ∈ s ∧
    ((ZMod.chineseRemainder h) (M*x+A)).2.val ∈ t
  have hi (i : ℕ) : P i ↔ (M*i+A)%m ∈ s ∧ (M*i+A)%n ∈ t := by
    dsimp only [P]
    rw [← Nat.cast_mul, ← Nat.cast_add, map_natCast]
    simp only [Prod.fst_natCast, Prod.snd_natCast, ZMod.val_natCast]
  have eqs : (range (m*n)).filter (fun i => (M*i+A)%m ∈ s ∧ (M*i+A)%n ∈ t) =
      (range (m*n)).filter (fun i : ℕ => P i) := by
    ext i
    simp only [mem_filter, mem_range, hi]
  rw [eqs, card_range_filter P]
  simpa [P, card_filter_val s hs, card_filter_val t ht] using
    (card_affine_crt_nat h M hM A (univ.filter (fun z : ZMod m => z.val ∈ s))
      (univ.filter (fun z : ZMod n => z.val ∈ t)))

end CarryDensityCRT
