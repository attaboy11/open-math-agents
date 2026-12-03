import Std

namespace FivePointPacket

/-- Sign products use Boolean equality, with true denoting positive. -/
def packet (a b c d : Bool) : Bool :=
  (a == b && b == c) || (a == b && c == d) || (b == c && c == d)

def mixed (a b c : Bool) : Bool := !((a == b) && (b == c))

/-- For the ten increasing triples in lexicographic order, the five four-label
packet conditions imply the three-term signed Grassmann–Plücker relation at
each of the five pivots. Labels inside each bracket are alternated. -/
theorem pivot_axioms : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool,
    (packet b0 b1 b3 b6 &&
     packet b0 b2 b4 b7 &&
     packet b1 b2 b5 b8 &&
     packet b3 b4 b5 b9 &&
     packet b6 b7 b8 b9) = true →
    (mixed (b0 == b5) (b1 != b4) (b2 == b3) &&
     mixed (!b0 == b8) (!b1 != b7) (!b2 == b6) &&
     mixed (b0 == b9) (!b3 != !b7) (!b4 == !b6) &&
     mixed (b1 == !b9) (b3 != !b8) (!b5 == b6) &&
     mixed (b2 == b9) (b4 != b8) (b5 == b7)) = true := by
  decide +kernel

end FivePointPacket
#print axioms FivePointPacket.pivot_axioms
