import PackingGlue

/-! A quarter-turn-invariant subset of the cells of an even square has
cardinality divisible by four, by cycling the two coordinate parities. -/

namespace A214294Sym

open Finset OMA.S_oeis_a214294

def turn (n : ℕ) (x : ℕ × ℕ) : ℕ × ℕ := (x.2, n-1-x.1)

private def parity (b : Bool) (k : ℕ) : Prop :=
  if b then k%2=0 else k%2≠0

private noncomputable def color (s : Finset (ℕ × ℕ)) (a b : Bool) : Finset (ℕ × ℕ) := by
  classical
  exact (s.filter fun x => parity a x.1).filter fun x => parity b x.2

private theorem mem_color {s : Finset (ℕ × ℕ)} {a b : Bool} {x : ℕ × ℕ} :
    x ∈ color s a b ↔ x ∈ s ∧ parity a x.1 ∧ parity b x.2 := by
  classical
  simp [color, and_assoc]

/-- Rotate the four parity classes of any invariant finite subset of an even square. -/
theorem four_dvd_cells {n : ℕ} (hn : Even n) (S : Finset (ℕ × ℕ))
    (bound : ∀ x ∈ S, x.1<n ∧ x.2<n)
    (stable : ∀ x ∈ S, turn n x ∈ S) : 4 ∣ S.card := by
  classical
  obtain ⟨k,hk⟩ := hn
  have grow (a b : Bool) : (color S a b).card ≤ (color S b (!a)).card := by
    apply Finset.card_le_card_of_injOn (turn n)
    · intro x hx
      obtain ⟨hs,hr,hc⟩ := mem_color.mp hx
      refine mem_color.mpr ⟨stable x hs,hc,?_⟩
      have hb := (bound x hs).1
      cases a <;> simp [parity,turn] at hr ⊢ <;> omega
    · intro x hx y hy he
      have h₁ := (bound x (mem_color.mp hx).1).1
      have h₂ := (bound y (mem_color.mp hy).1).1
      have ha := congrArg Prod.fst he
      have hb := congrArg Prod.snd he
      simp only [turn] at ha hb
      exact Prod.ext (by omega) ha
  have a := grow true true
  have b := grow true false
  have c := grow false false
  have d := grow false true
  simp only [Bool.not_true, Bool.not_false] at a b c d
  have split (u : Bool) :
      (color S u true).card + (color S u false).card = (S.filter fun x => parity u x.1).card := by
    simpa [color, parity] using
      (S.filter fun x => parity u x.1).card_filter_add_card_filter_not (fun x => x.2%2=0)
  have rows : (S.filter fun x => parity true x.1).card +
      (S.filter fun x => parity false x.1).card = S.card := by
    simpa [parity] using S.card_filter_add_card_filter_not (fun x => x.1%2=0)
  have st := split true
  have sf := split false
  exact ⟨(color S true true).card, by omega⟩

theorem four_dvd_covered {n : ℕ} (hn : Even n) {F : Finset (Finset (ℕ × ℕ))}
    (hF : IsPacking n F) (closed : ∀ s ∈ F, s.image (turn n) ∈ F) :
    4 ∣ (F.biUnion id).card := by
  apply four_dvd_cells hn
  · intro x hx
    have hm := A214294Glue.covered_subset_board hF hx
    simpa [A214294Glue.board] using hm
  · intro x hx
    obtain ⟨s,hs,hx⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨s.image (turn n),closed s hs,mem_image.mpr ⟨x,hx,rfl⟩⟩

end A214294Sym

#print axioms A214294Sym.four_dvd_covered
