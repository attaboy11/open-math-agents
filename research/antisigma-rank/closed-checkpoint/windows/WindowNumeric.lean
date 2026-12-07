import LocalMask
namespace WindowNumeric

def slice (s b words : Nat) := (s >>> (32*b)) &&& ((1 <<< (32*words))-1)
def checkMask (s b l d : Nat) := LocalCompute.offsetMask b l (slice s b (l+4)) d
def flags (b l : Nat) := (([1,5,8585,16119,29886159].filter fun x : Nat =>
    decide (b≤x ∧ x<b+l)).map fun x => 1 <<< (32*(x-b)+31)).foldr (· ||| ·) 0
def target (b l d : Nat) := if d=1 then flags b l else 0

def test (s b l : Nat) : Bool :=
  checkMask s b l 1 == target b l 1 && checkMask s b l 2 == target b l 2 &&
    checkMask s b l 3 == target b l 3 && checkMask s b l 4 == target b l 4

end WindowNumeric
