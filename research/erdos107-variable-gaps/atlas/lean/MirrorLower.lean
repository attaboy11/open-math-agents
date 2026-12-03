import SixPointAtlas

namespace MirrorLower

/-- Arbitrary base, followed by the five prescribed horizontal gaps. -/
def columns (base a b c d e : ℝ) : Fin 6 → ℝ :=
  ![base, base+a, base+a+b, base+a+b+c, base+a+b+c+d, base+a+b+c+d+e]

def wall (a b c d e : ℝ) : ℝ := b*d*(a+b+c+d+e)-a*c*e

theorem reversal (a b c d e : ℝ) : wall e d c b a = wall a b c d e := by
  unfold wall
  ring

def D (x y : Fin 6 → ℝ) (i j k : Fin 6) : ℝ :=
  (x j-x i)*(y k-y i) - (x k-x i)*(y j-y i)

theorem certificate (base a b c d e : ℝ) (y : Fin 6 → ℝ) :
    let x := columns base a b c d e
    let L := a+b+c+d+e
    wall a b c d e * D x y 0 1 3 =
      d*(b+c)*L * D x y 0 1 2 - a*c*(b+c) * D x y 0 4 5 +
      a*c*(a+b+c+d) * D x y 1 3 5 - a*(b+c)*L * D x y 2 3 4 := by
  dsimp [D, wall, columns]
  ring

/-- The full twenty strict signs of the mask are realizable on these columns. -/
def supports (x : Fin 6 → ℝ) (p : Nat) : Prop :=
  ∃ y : Fin 6 → ℝ, ∀ t : Fin 20,
    let (i,j,k) := SixRealization.tripleAt t
    if p.testBit t.val then 0 < D x y i j k else D x y i j k < 0

theorem forces_positive {base a b c d e : ℝ} (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (hd : 0<d) (he : 0<e) (h : supports (columns base a b c d e) 32255) :
    0 < wall a b c d e := by
  let x := columns base a b c d e
  obtain ⟨y,h⟩ := h
  have t0 : 0 < D x y 0 1 2 := h 0
  have t1 : 0 < D x y 0 1 3 := h 1
  have t9 : D x y 0 4 5 < 0 := h 9
  have t14 : 0 < D x y 1 3 5 := h 14
  have t16 : D x y 2 3 4 < 0 := h 16
  apply (mul_pos_iff_of_pos_right t1).1
  rw [certificate]
  change 0 < d*(b+c)*(a+b+c+d+e)*D x y 0 1 2 - a*c*(b+c)*D x y 0 4 5 +
    a*c*(a+b+c+d)*D x y 1 3 5 - a*(b+c)*(a+b+c+d+e)*D x y 2 3 4
  have A := mul_pos (show 0 < d*(b+c)*(a+b+c+d+e) by positivity) t0
  have B := mul_neg_of_pos_of_neg (show 0 < a*c*(b+c) by positivity) t9
  have C := mul_pos (show 0 < a*c*(a+b+c+d) by positivity) t14
  have E := mul_neg_of_pos_of_neg (show 0 < a*(b+c)*(a+b+c+d+e) by positivity) t16
  linarith only [A,B,C,E]

theorem forces_negative {base a b c d e : ℝ} (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (hd : 0<d) (he : 0<e) (h : supports (columns base a b c d e) 81918) :
    wall a b c d e < 0 := by
  let x := columns base a b c d e
  obtain ⟨y,h⟩ := h
  have t0 : D x y 0 1 2 < 0 := h 0
  have t1 : 0 < D x y 0 1 3 := h 1
  have t9 : 0 < D x y 0 4 5 := h 9
  have t14 : D x y 1 3 5 < 0 := h 14
  have t16 : 0 < D x y 2 3 4 := h 16
  by_contra hn
  have hnon : 0 ≤ wall a b c d e := le_of_not_gt hn
  apply (not_lt_of_ge (mul_nonneg hnon t1.le))
  rw [certificate]
  change d*(b+c)*(a+b+c+d+e)*D x y 0 1 2 - a*c*(b+c)*D x y 0 4 5 +
    a*c*(a+b+c+d)*D x y 1 3 5 - a*(b+c)*(a+b+c+d+e)*D x y 2 3 4 < 0
  have A := mul_neg_of_pos_of_neg (show 0 < d*(b+c)*(a+b+c+d+e) by positivity) t0
  have B := mul_pos (show 0 < a*c*(b+c) by positivity) t9
  have C := mul_neg_of_pos_of_neg (show 0 < a*c*(a+b+c+d) by positivity) t14
  have E := mul_pos (show 0 < a*(b+c)*(a+b+c+d+e) by positivity) t16
  linarith only [A,B,C,E]

theorem reflected_pair_excludes (u v a b c d e : ℝ) (ha : 0<a) (hb : 0<b)
    (hc : 0<c) (hd : 0<d) (he : 0<e) :
    ¬ ((supports (columns u a b c d e) 32255 ∨ supports (columns v e d c b a) 32255) ∧
       (supports (columns u a b c d e) 81918 ∨ supports (columns v e d c b a) 81918)) := by
  rintro ⟨h₁,h₂⟩
  have pos : 0 < wall a b c d e := h₁.elim (forces_positive ha hb hc hd he)
    (fun h => reversal a b c d e ▸ forces_positive he hd hc hb ha h)
  have neg : wall a b c d e < 0 := h₂.elim (forces_negative ha hb hc hd he)
    (fun h => reversal a b c d e ▸ forces_negative he hd hc hb ha h)
  exact (not_lt_of_ge pos.le) neg

theorem selected_patterns_valid :
    SixPackets.valid 32255 = true ∧ SixPackets.valid 81918 = true := by decide

/-- Even after arbitrary translation and positive horizontal rescaling of the
reflected grid, the two grids cannot cover all realizable six-label sign masks. -/
theorem no_reflected_atlas (u v a b c d e r : ℝ) (ha : 0<a) (hb : 0<b)
    (hc : 0<c) (hd : 0<d) (he : 0<e) (hr : 0<r) :
    ¬ ∀ p : Fin (2^20), SixPackets.valid p.val = true →
      supports (columns u a b c d e) p.val ∨
      supports (columns v (r*e) (r*d) (r*c) (r*b) (r*a)) p.val := by
  intro h
  have scaled : wall (r*e) (r*d) (r*c) (r*b) (r*a) = r^3 * wall a b c d e := by
    unfold wall
    ring
  have plus := h 32255 selected_patterns_valid.1
  have minus := h 81918 selected_patterns_valid.2
  have pos : 0 < wall a b c d e := by
    rcases plus with h₁ | h₁
    · exact forces_positive ha hb hc hd he h₁
    · have z := forces_positive (mul_pos hr he) (mul_pos hr hd) (mul_pos hr hc)
        (mul_pos hr hb) (mul_pos hr ha) h₁
      rw [scaled] at z
      exact (mul_pos_iff_of_pos_left (pow_pos hr 3)).1 z
  rcases minus with h₂ | h₂
  · exact (not_lt_of_ge pos.le) (forces_negative ha hb hc hd he h₂)
  · have z := forces_negative (mul_pos hr he) (mul_pos hr hd) (mul_pos hr hc)
      (mul_pos hr hb) (mul_pos hr ha) h₂
    rw [scaled] at z
    exact (not_lt_of_ge (mul_pos (pow_pos hr 3) pos).le) z

end MirrorLower

#print axioms MirrorLower.reflected_pair_excludes
#print axioms MirrorLower.selected_patterns_valid
#print axioms MirrorLower.no_reflected_atlas
