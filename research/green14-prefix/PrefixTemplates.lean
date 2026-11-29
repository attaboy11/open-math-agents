import Mathlib.Data.Fin.Basic

namespace OMA.Endpoint120

def Goal (N : Nat) (c : Nat → Bool) : Prop :=
  ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 14) * d < N ∧
    ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a + t.val * d) = b


/-- Two distinct red points force the third point completing their
nonconstant three-term arithmetic progression to be blue. -/
def forcedBy (red : List Nat) (bound y : Nat) : Bool :=
  red.any fun x => red.any fun z => decide (x < bound ∧ z < bound ∧ y < bound ∧ x ≠ z ∧
    (x + z = 2*y ∨ x + y = 2*z ∨ y + z = 2*x))

private theorem redTriple {N : Nat} {c : Nat → Bool} (h : ¬Goal N c)
    {x y z : Nat} (hx : x < N) (hz : z < N) (ne : x ≠ z) (ap : x+z=2*y)
    (rx : c x = true) (ry : c y = true) (rz : c z = true) : False := by
  have asc : ∀ a b e : Nat, a < b → b < e → e < N → a+e=2*b →
      c a = true → c b = true → c e = true → False := by
    intro a b e hab hbe hen eq ra rb re
    apply h
    refine ⟨true,a,b-a,by omega,?_,?_⟩
    · change a+2*(b-a)<N
      omega
    · intro t ht
      change t.val ≤ 2 at ht
      rcases (show t.val=0 ∨ t.val=1 ∨ t.val=2 by omega) with a0 | a1 | a2
      · simpa [a0] using ra
      · rw [a1, Nat.one_mul, show a+(b-a)=b by omega]; exact rb
      · rw [a2, show a+2*(b-a)=e by omega]; exact re
  by_cases ord : x<z
  · exact asc x y z (by omega) (by omega) hz ap rx ry rz
  · exact asc z y x (by omega) (by omega) hx (by omega) rz ry rx

private theorem forcedBy_sound {red : List Nat} {N y : Nat} {c : Nat → Bool}
    (h : ¬Goal N c) (r : ∀ k ∈ red, c k=true) (cert : forcedBy red N y) : c y = false := by
  unfold forcedBy at cert
  simp only [List.any_eq_true, decide_eq_true_eq] at cert
  obtain ⟨x,hx,z,hz,hxN,hzN,hyN,hne,eq⟩ := cert
  cases e : c y with
  | false => rfl
  | true =>
    exfalso
    rcases eq with eq | eq | eq
    · exact redTriple h hxN hzN hne eq (r x hx) e (r z hz)
    · exact redTriple h hxN hyN (by omega) eq (r x hx) (r z hz) e
    · exact redTriple h hyN hzN (by omega) eq e (r x hx) (r z hz)

theorem blocksBlueRow {N a d : Nat} (red : List Nat) (c : Nat → Bool)
    (h : ¬Goal N c) (hd : 0<d) (hend : a+14*d<N)
    (cert : ∀ t : Fin 15, forcedBy red N (a+t.val*d)) : ¬∀ x ∈ red, c x=true := by
  intro r
  apply h
  refine ⟨false,a,d,hd,by simpa using hend,?_⟩
  intro t _
  exact forcedBy_sound h r (cert t)

/-- Every monochromatic progression on the shorter board maps to one on the
longer board under an increasing affine map. Reflection is covered separately. -/
theorem affineGoal {n N o s : Nat} {c : Nat → Bool} (hs : 0<s)
    (inc : ∀ i, i<n → o+s*i<N) (g : Goal n (fun i => c (o+s*i))) : Goal N c := by
  obtain ⟨b,a,d,hd,hit,hcol⟩ := g
  refine ⟨b,o+s*a,s*d,Nat.mul_pos hs hd,?_,?_⟩
  · simpa only [Nat.mul_add, Nat.add_assoc, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using inc _ hit
  · intro t ht
    simpa only [Nat.mul_add, Nat.add_assoc, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hcol t ht

theorem affineBlocked {n N o s : Nat} {c : Nat → Bool} {red : List Nat}
    (hs : 0<s) (bound : o+s*(n-1)<N)
    (h : ¬Goal N c)
    (rule : ∀ f : Nat → Bool, ¬Goal n f → ¬∀ x ∈ red, f x=true) :
    ¬∀ x ∈ red, c (o+s*x)=true := by
  apply rule (fun i => c (o+s*i))
  intro g
  apply h
  apply affineGoal hs _ g
  intro i hi
  have := Nat.mul_le_mul_left s (show i ≤ n-1 by omega)
  omega

structure RedPattern where
  span : Nat
  start : Nat
  step : Nat
  red : List Nat
  deriving DecidableEq, Repr

def RedPattern.checks (v : RedPattern) : Bool :=
  decide (0 < v.step ∧ v.start+14*v.step≤v.span) &&
    (List.range 15).all (fun i => forcedBy v.red (v.span+1) (v.start+i*v.step))

/-- Selected subpatterns of the three suffix witnesses published by
@PanPapag in Left to Solve note 461505, followed by their reflections. -/
def prefixPatterns : List RedPattern :=
  [⟨104, 0, 7, [22, 36, 37, 39, 53, 60, 76, 78, 104]⟩,
   ⟨104, 6, 7, [0, 26, 28, 44, 51, 65, 67, 68, 82]⟩,
   ⟨196, 0, 14, [44, 74, 78, 106, 120, 123, 152, 156, 169]⟩,
   ⟨196, 0, 14, [27, 40, 44, 73, 76, 90, 118, 122, 152]⟩,
   ⟨208, 0, 14, [37, 44, 72, 74, 106, 120, 152, 156, 208]⟩,
   ⟨208, 12, 14, [0, 52, 56, 88, 102, 134, 136, 164, 171]⟩,
   ⟨188, 0, 8, [46, 60, 65, 69, 76, 82, 86, 114, 130, 188]⟩,
   ⟨188, 76, 8, [0, 58, 74, 102, 106, 112, 119, 123, 128, 142]⟩,
   ⟨98, 0, 7, [23, 26, 27, 32, 45, 52, 68, 69, 75, 85]⟩,
   ⟨98, 0, 7, [13, 23, 29, 30, 46, 53, 66, 71, 72, 75]⟩,
   ⟨140, 0, 10, [34, 47, 48, 58, 64, 76, 77, 79, 102, 116]⟩,
   ⟨140, 0, 10, [24, 38, 61, 63, 64, 76, 82, 92, 93, 106]⟩,
   ⟨140, 0, 10, [34, 44, 48, 58, 64, 76, 77, 79, 102, 116]⟩,
   ⟨140, 0, 10, [24, 38, 61, 63, 64, 76, 82, 92, 96, 106]⟩,
   ⟨167, 0, 9, [19, 38, 41, 52, 58, 73, 89, 125, 142, 167]⟩,
   ⟨167, 41, 9, [0, 25, 42, 78, 94, 109, 115, 126, 129, 148]⟩,
   ⟨194, 0, 6, [19, 32, 38, 40, 52, 68, 106, 124, 194]⟩,
   ⟨194, 110, 6, [0, 70, 88, 126, 142, 154, 156, 162, 175]⟩,
   ⟨194, 0, 6, [19, 32, 40, 52, 67, 68, 106, 134, 194]⟩,
   ⟨194, 110, 6, [0, 60, 88, 126, 127, 142, 154, 162, 175]⟩,
   ⟨194, 0, 6, [19, 32, 38, 52, 68, 77, 106, 124, 194]⟩,
   ⟨194, 110, 6, [0, 70, 88, 117, 126, 142, 156, 162, 175]⟩,
   ⟨194, 0, 6, [19, 32, 38, 40, 52, 68, 106, 134, 194]⟩,
   ⟨194, 110, 6, [0, 60, 88, 126, 142, 154, 156, 162, 175]⟩]

theorem checkedPrefixPatterns : prefixPatterns.all RedPattern.checks = true := by
  decide +kernel

/-- On every arithmetic copy of a checked pattern, one of the displayed
points must be blue in a coloring without a red triple or blue 15-AP. -/
theorem prefixPattern_rule (v : RedPattern) (hv : v ∈ prefixPatterns) {c : Nat → Bool}
    {N o s : Nat} (h : ¬Goal N c) (hs : 0<s) (bound : o+s*v.span<N) :
    ¬∀ x ∈ v.red, c (o+s*x)=true := by
  have xt := List.all_eq_true.mp checkedPrefixPatterns v hv
  unfold RedPattern.checks at xt
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at xt
  obtain ⟨⟨hd, he⟩, cert⟩ := xt
  apply affineBlocked (n:=v.span+1) hs (by simpa using bound) h
  intro f avoid
  exact blocksBlueRow v.red f avoid hd (by omega) (fun t => cert t.val t.isLt)

#print axioms prefixPattern_rule

end OMA.Endpoint120
