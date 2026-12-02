import Std

/-! Four ternary clauses suffice for a four-sign packet. -/

namespace Unrestricted107

def betweenSigns (x y z : Bool) : Prop := x = y ∨ y = z

/-- This is the packet condition used in the registered finite cup-cap reductions. -/
def monotonePacket (x y z w : Bool) : Prop :=
  (x = y ∧ y = z) ∨ (x = y ∧ z = w) ∨ (y = z ∧ z = w)

/-- Test adjacent pairs against the first sign. Each betweenSigns condition
excludes just 010 and 101, hence contributes two ternary CNF clauses. -/
theorem packet_four_clauses (x y z w : Bool) :
    monotonePacket x y z w ↔ betweenSigns x y z ∧ betweenSigns x z w := by
  unfold monotonePacket betweenSigns
  cases x <;> cases y <;> cases z <;> cases w <;>
    decide

end Unrestricted107

#print axioms Unrestricted107.packet_four_clauses
