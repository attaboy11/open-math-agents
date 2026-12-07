import LocalCompute
namespace LocalCompute
def offsetMask (A l sigma d : Nat) : Nat :=
  let Q := pow32 l
  let ones := (Q-1)/(2^32-1)
  let ramp := (l*Q+1-(ones+Q))/(2^32-1)
  let high := ones <<< 31
  let u := (sigma >>> (32*d)) &&& (Q-1)
  let v := (sigma &&& (Q-1)) + ramp*d + ones*(A*d + d*(d+1)/2)
  high ^^^ (((u ^^^ v) + (high-ones)) &&& high)
def blockMaskTest (A l Q h e1 e2 e3 e4 : Nat) : Bool :=
  let s := tree A (A+l+3) Q 1 h
  offsetMask A l s 1 == e1 && offsetMask A l s 2 == e2 &&
  offsetMask A l s 3 == e3 && offsetMask A l s 4 == e4
end LocalCompute
