import PackedCompute
namespace AntisigmaReview
open PackedAntisigma

/-- A dense artificial input with a repeated nonzero word in every lane,
including the four lookahead lanes. All four arithmetic offsets are nonzero. -/
def uniform (N : Nat) : Nat :=
  (((1 <<< (32*(N+5))) - 1)/(B-1)) * 89509143

def oneMask (N : Nat) : Bool := matchMask (uniform N) N 4 == 0
def fourMasks (N : Nat) : Bool :=
  let S := uniform N
  matchMask S N 1 == 0 && matchMask S N 2 == 0 &&
    matchMask S N 3 == 0 && matchMask S N 4 == 0

end AntisigmaReview
