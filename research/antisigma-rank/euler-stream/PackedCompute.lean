import Newton

namespace PackedAntisigma

/-- Four nonnegative polynomials store the positive and negative parts of
the pentagonal Euler series and of its negative Euler derivative. -/
structure Jet where
  pos : Nat
  neg : Nat
  derPos : Nat
  derNeg : Nat
deriving Inhabited, Repr

def B : Nat := 2^32
def pm (k : Nat) := k*(3*k-1)/2
def pp (k : Nat) := k*(3*k+1)/2

def leaf (N k : Nat) : Jet :=
  let d := pm k
  if N<d then ⟨0,0,0,0⟩ else
    let e := pp k
    let power := if e≤N then (1 <<< (32*(e-d))) else 0
    let a := 1+power
    let b := d+e*power
    if k%2=0 then ⟨a,0,0,b⟩ else ⟨0,a,b,0⟩

def join (a b : Jet) (shift : Nat) : Jet :=
  ⟨a.pos + (b.pos <<< shift), a.neg + (b.neg <<< shift),
   a.derPos + (b.derPos <<< shift), a.derNeg + (b.derNeg <<< shift)⟩

/-- The blocks have contiguous k ranges, with degree offsets factored out. -/
def tree (N k : Nat) : Nat → Jet
  | 0 => leaf N k
  | h+1 =>
    if N<pm k then ⟨0,0,0,0⟩ else
      let j := k+2^h
      join (tree N k h) (tree N j h) (32*(pm j-pm k))

def mask (b : Nat) := (1 <<< b)-1
def negpart (a b bits : Nat) :=
  if b ≤ a then (a-b) &&& mask bits else ((1 <<< bits) - ((b-a) &&& mask bits)) &&& mask bits

/-- Newton lift modulo 2^bits. -/
def liftInverse (D bits : Nat) : Nat → Nat
  | 0 => 1
  | k+1 =>
    let newBits := min (2^(k+1)) bits
    let lo := mask newBits
    let prior := liftInverse D bits k
    prior * negpart 2 ((D &&& lo)*prior) newBits &&& lo

def packedSigma (maxIndex h : Nat) : Nat :=
  let N := maxIndex+4
  let bits := 32*(N+1)
  let T := tree N 1 h
  let den := negpart (1+(T.pos <<< 32)) (T.neg <<< 32) bits
  let num := negpart (T.derPos <<< 32) (T.derNeg <<< 32) bits
  (LowBitInverse.inverse den bits * num) &&& mask bits

def matchMask (sigma n d : Nat) : Nat :=
  let bits := 32*(n+1)
  let q := 1 <<< bits
  let ones := (q-1)/(B-1)
  let ramp := (n*q+1-ones)/(B-1)
  let high := ones <<< 31
  let U := (sigma >>> (32*d)) &&& (q-1)
  let V := (sigma &&& (q-1)) + ramp*d + ones*(d*(d+1)/2)
  high ^^^ (((U ^^^ V) + (high-ones)) &&& high)

def expected1 (N : Nat) := ([0,1,5,8585,16119,29886159].filter (· ≤ N)).foldl
  (fun a i => a ||| (1 <<< (32*i+31))) 0

def check (N h : Nat) : Bool :=
  let S := packedSigma N h
  matchMask S N 1 == expected1 N &&
    matchMask S N 2 == 1 <<< 31 && matchMask S N 3 == 0 && matchMask S N 4 == 0

end PackedAntisigma
