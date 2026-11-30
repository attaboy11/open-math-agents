import Mathlib.Data.Fin.Basic

/- Generic AP/affine soundness from the attaboy11 Green14 prefix-template proof. -/

namespace OMA.EndpointSix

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

def sixPatterns : List RedPattern :=
  [⟨56, 14, 3, [0, 19, 28, 31, 36, 39]⟩,
   ⟨59, 17, 3, [0, 19, 28, 31, 36, 39]⟩,
   ⟨62, 20, 3, [0, 19, 28, 31, 36, 39]⟩,
   ⟨58, 8, 3, [0, 22, 24, 34, 36, 58]⟩,
   ⟨60, 8, 3, [0, 22, 24, 34, 36, 60]⟩,
   ⟨50, 8, 3, [0, 22, 25, 27, 34, 36]⟩,
   ⟨60, 10, 3, [0, 24, 26, 36, 38, 60]⟩,
   ⟨62, 10, 3, [0, 24, 26, 36, 38, 62]⟩,
   ⟨53, 11, 3, [0, 25, 27, 34, 36, 39]⟩,
   ⟨42, 0, 3, [2, 4, 22, 26, 31, 35]⟩,
   ⟨42, 0, 3, [7, 11, 16, 20, 38, 40]⟩,
   ⟨42, 0, 3, [8, 11, 13, 20, 22, 25]⟩,
   ⟨42, 0, 3, [10, 17, 20, 25, 26, 28]⟩,
   ⟨42, 0, 3, [11, 14, 16, 23, 25, 28]⟩,
   ⟨42, 0, 3, [13, 14, 16, 23, 26, 28]⟩,
   ⟨42, 0, 3, [14, 16, 17, 22, 25, 32]⟩,
   ⟨42, 0, 3, [14, 16, 17, 23, 25, 28]⟩,
   ⟨42, 0, 3, [14, 16, 17, 25, 26, 28]⟩,
   ⟨42, 0, 3, [14, 16, 19, 26, 28, 29]⟩,
   ⟨50, 0, 3, [14, 16, 23, 25, 28, 50]⟩,
   ⟨42, 0, 3, [14, 17, 19, 25, 26, 28]⟩,
   ⟨42, 0, 3, [14, 17, 19, 26, 28, 31]⟩,
   ⟨53, 0, 3, [14, 17, 19, 26, 28, 53]⟩,
   ⟨42, 0, 3, [17, 20, 22, 29, 31, 34]⟩,
   ⟨56, 0, 3, [17, 20, 25, 28, 37, 56]⟩,
   ⟨59, 0, 3, [20, 23, 28, 31, 40, 59]⟩,
   ⟨62, 0, 3, [23, 26, 31, 34, 43, 62]⟩]

theorem checkedSixPatterns : sixPatterns.all RedPattern.checks = true := by
  decide +kernel

/-- On every arithmetic copy of a checked pattern, one of the displayed
points must be blue in a coloring without a red triple or blue 15-AP. -/
theorem sixPattern_rule (v : RedPattern) (hv : v ∈ sixPatterns) {c : Nat → Bool}
    {N o s : Nat} (h : ¬Goal N c) (hs : 0<s) (bound : o+s*v.span<N) :
    ¬∀ x ∈ v.red, c (o+s*x)=true := by
  have xt := List.all_eq_true.mp checkedSixPatterns v hv
  unfold RedPattern.checks at xt
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at xt
  obtain ⟨⟨hd, he⟩, cert⟩ := xt
  apply affineBlocked (n:=v.span+1) hs (by simpa using bound) h
  intro f avoid
  exact blocksBlueRow v.red f avoid hd (by omega) (fun t => cert t.val t.isLt)

#print axioms sixPattern_rule

end OMA.EndpointSix
