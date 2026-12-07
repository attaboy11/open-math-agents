import Fast
import PackedCompute
namespace PackedAntisigma
def fastSigma (maxIndex h : Nat) : Nat :=
  let N := maxIndex+4
  let bits := 32*(N+1)
  let T := tree N 1 h
  let den := negpart (1+(T.pos <<< 32)) (T.neg <<< 32) bits
  let num := negpart (T.derPos <<< 32) (T.derNeg <<< 32) bits
  (LowBitInverse.fast den bits * num) &&& mask bits

def fastCheck (N h : Nat) : Bool :=
  let S := fastSigma N h
  matchMask S N 1 == expected1 N &&
    matchMask S N 2 == 1 <<< 31 && matchMask S N 3 == 0 && matchMask S N 4 == 0


end PackedAntisigma
