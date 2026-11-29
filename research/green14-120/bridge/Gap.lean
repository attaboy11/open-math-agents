import Bridge

namespace OMA.Endpoint120

/-- A coloring avoiding a blue fifteen-term progression has a red point in
every interval of fifteen consecutive board positions. -/
theorem redInWindow {c : Nat → Bool} (h : ¬Goal 218 c) (a : Nat) (ha : a + 14 < 218) :
    ∃ k : Nat, a ≤ k ∧ k ≤ a + 14 ∧ c k = true := by
  by_contra he
  apply h
  refine ⟨false, a, 1, by decide, by simpa using ha, ?_⟩
  intro t _
  simp only [Nat.mul_one]
  cases hx : c (a + t.val) with
  | false => rfl
  | true => exact False.elim (he ⟨a + t.val, by omega, by omega, hx⟩)

/-- A red pair forces the reflected points at either end to be blue. -/
theorem forcedBlue {c : Nat → Bool} (h : ¬Goal 218 c)
    {a d : Nat} (hd : 0 < d) (hb : a + 2 * d < 218)
    (h₁ : c a = true) (h₂ : c (a+d) = true) : c (a+2*d) = false := by
  cases hv : c (a+2*d) with
  | false => rfl
  | true =>
    exfalso
    apply h
    refine ⟨true, a, d, hd, by simpa using hb, ?_⟩
    intro t ht
    change t.val ≤ 2 at ht
    rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with hh | hh | hh
    · simpa [hh] using h₁
    · simpa [hh] using h₂
    · simpa only [hh] using hv

/-- In each registered case a fifteen-point interval ends just before p.
Its rightmost red is one of six possible (q,p) pairs.  The reflected
position 2p-q is therefore blue, ruling out the next equal red gap. -/
theorem sixRedPairs {c : Nat → Bool} {p : Nat} (hmin : 120 ≤ p) (hmax : p ≤ 122)
    (h : ¬Goal 218 c) (hr : c p = true)
    (hblue : ∀ x, 108 ≤ x → x < p → c x = false) :
    ∃ q : Nat, p-15 ≤ q ∧ q ≤ 107 ∧ c q = true ∧
      (∀ x, q < x → x < p → c x = false) ∧ c (2*p-q) = false := by
  obtain ⟨q₀,hlo,hhi,hred⟩ := redInWindow h (p-15) (by omega)
  have hq : q₀ ≤ 107 := by
    by_contra hu
    have := hblue q₀ (by omega) (by omega)
    simp_all
  have base : ∃ q, p-15 ≤ q ∧ q ≤ 107 ∧ c q = true ∧
      (∀ x, q < x → x < p → c x = false) := by
    by_cases e107 : c 107 = true
    · exact ⟨107,by omega,by omega,e107,fun x hx => hblue x (by omega)⟩
    have f107 : c 107 = false := Bool.eq_false_iff.mpr e107
    by_cases e106 : c 106 = true
    · by_cases lo106 : p-15 ≤ 106
      · refine ⟨106,lo106,by omega,e106,?_⟩
        intro x hx hb
        rcases (show x=107 ∨ 108 ≤ x by omega) with rfl | hx'
        · exact f107
        · exact hblue x hx' hb
      · have : q₀=107 := by omega
        exact False.elim (e107 (this ▸ hred))
    have f106 : c 106 = false := Bool.eq_false_iff.mpr e106
    have hq105 : q₀ = 105 := by
      have n107 : q₀ ≠ 107 := fun eq => e107 (eq ▸ hred)
      have n106 : q₀ ≠ 106 := fun eq => e106 (eq ▸ hred)
      omega
    refine ⟨q₀,hlo,hq,hred,?_⟩
    intro x hx hb
    rcases (show x=106 ∨ x=107 ∨ 108 ≤ x by omega) with rfl | rfl | hx'
    · exact f106
    · exact f107
    · exact hblue x hx' hb
  obtain ⟨q,hlq,huq,hqred,hgap⟩ := base
  refine ⟨q,hlq,huq,hqred,hgap,?_⟩
  let d := p-q
  have hp : q+d = p := by dsimp [d]; omega
  have he : q+2*d = 2*p-q := by dsimp [d];omega
  have refl := forcedBlue h (a:=q) (d:=d) (by dsimp [d];omega)
    (by dsimp [d];omega) hqred (hp.symm ▸ hr)
  exact he ▸ refl

end OMA.Endpoint120
