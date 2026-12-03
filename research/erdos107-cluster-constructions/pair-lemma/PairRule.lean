import Mathlib

namespace PairExpansion

/-- Four signs in the order abc, abd, acd, bcd. An affine dependence
has two coefficients of either sign precisely for a convex quadruple. -/
def quad (a b c d : Bool) : Bool :=
  ((d.toNat + (!c).toNat + b.toNat + (!a).toNat) == 2)

private theorem quad_left : ∀ s t u : Bool, quad s t u u = true ↔ s=t := by decide
private theorem quad_mid : ∀ s t u : Bool, quad s u u t = true ↔ s=t := by decide
private theorem quad_right : ∀ s t u : Bool, quad u u s t = true ↔ s=t := by decide
private theorem quad_twice : ∀ s t : Bool, quad s s t t = true := by decide

variable {I : Type*} [LinearOrder I]

/-- Triple signs in sorted center order. The two members of each pair
have a fixed order. Their oriented line gives `side` against another center. -/
def turn (orig : I → I → I → Bool) (side : I → I → Bool) (a b c : I) : Bool :=
  if a=b then side a c else if b=c then side b a else orig a b c

/-- Every four-element subcollection in a selection with m(i)=0,1,2
is convex. Sorted center tuples can repeat only when both copies are selected. -/
def expanded (orig : I → I → I → Bool) (side : I → I → Bool) (m : I → Nat) : Prop :=
  ∀ a b c d : I, a≤b → b≤c → c≤d → a<c → b<d →
    0 < m a → 0 < m b → 0 < m c → 0 < m d →
    (a=b → 1 < m a) → (b=c → 1 < m b) → (c=d → 1 < m c) →
    quad (turn orig side a b c) (turn orig side a b d)
      (turn orig side a c d) (turn orig side b c d) = true

def centerConvex (orig : I → I → I → Bool) (m : I → Nat) : Prop :=
  ∀ a b c d : I, a<b → b<c → c<d → 0 < m a → 0 < m b → 0 < m c → 0 < m d →
    quad (orig a b c) (orig a b d) (orig a c d) (orig b c d) = true

/-- At each doubled center, the other selected centers have equal signs
against its split line. This sorted-triple form checks all pairs. -/
def supportsSplits (side : I → I → Bool) (m : I → Nat) : Prop :=
  ∀ a b c : I, a<b → b<c → 0 < m a → 0 < m b → 0 < m c →
    (1 < m a → side a b=side a c) ∧
    (1 < m b → side b a=side b c) ∧
    (1 < m c → side c a=side c b)

theorem exact_rule (orig : I → I → I → Bool) (side : I → I → Bool) (m : I → Nat) :
    expanded orig side m ↔ centerConvex orig m ∧ supportsSplits side m := by
  constructor
  · intro h
    constructor
    · intro a b c d ab bc cd ma mb mc md
      have ac := lt_trans ab bc
      have bd := lt_trans bc cd
      have q := h a b c d ab.le bc.le cd.le ac bd ma mb mc md
        (fun e => (ab.ne e).elim) (fun e => (bc.ne e).elim) (fun e => (cd.ne e).elim)
      simpa [turn,ab.ne,bc.ne,cd.ne,ac.ne,bd.ne] using q
    · intro a b c ab bc ma mb mc
      have ac := lt_trans ab bc
      constructor
      · intro twice
        have q := h a a b c le_rfl ab.le bc.le ab ac ma ma mb mc
          (fun _ => twice) (fun e => (ab.ne e).elim) (fun e => (bc.ne e).elim)
        simpa [turn,ab.ne,bc.ne,ac.ne,quad_left] using q
      constructor
      · intro twice
        have q := h a b b c ab.le le_rfl bc.le ab bc ma mb mb mc
          (fun e => (ab.ne e).elim) (fun _ => twice) (fun e => (bc.ne e).elim)
        simpa [turn,ab.ne,bc.ne,ac.ne,quad_mid] using q
      · intro twice
        have q := h a b c c ab.le bc.le le_rfl ac bc ma mb mc mc
          (fun e => (ab.ne e).elim) (fun e => (bc.ne e).elim) (fun _ => twice)
        simpa [turn,ab.ne,bc.ne,ac.ne,quad_right] using q
  · rintro ⟨old,support⟩ a b c d ab bc cd ac bd ma mb mc md dab dbc dcd
    rcases lt_or_eq_of_le ab with ab | rfl
    · rcases lt_or_eq_of_le bc with bc | rfl
      · rcases lt_or_eq_of_le cd with cd | rfl
        · simpa [turn,ab.ne,bc.ne,cd.ne,ac.ne,bd.ne] using old a b c d ab bc cd ma mb mc md
        · simpa [turn,ab.ne,bc.ne,ac.ne,quad_right] using
            (support a b c ab bc ma mb mc).2.2 (dcd rfl)
      · simpa [turn,ab.ne,bd.ne,(ab.trans bd).ne,quad_mid] using
          (support a b d ab bd ma mb md).2.1 (dbc rfl)
    · rcases lt_or_eq_of_le cd with cd | rfl
      · simpa [turn,ac.ne,cd.ne,bd.ne,quad_left] using
          (support a c d ac cd ma mc md).1 (dab rfl)
      · simp [turn,ac.ne,quad_twice]

end PairExpansion
#print axioms PairExpansion.exact_rule
