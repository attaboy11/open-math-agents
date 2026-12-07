namespace LocalCompute

def pow32 (e : Nat) : Nat := 1 <<< (32*e)

def weighted (q b : Nat) : Nat := if q=b then q else q+b

def row (A T q : Nat) : Nat :=
  let lo := max q ((A+q-1)/q)
  let m := T/q+1-lo
  if m=0 then 0 else
  if m=1 then weighted q lo <<< (32*(q*lo-A)) else
    let slope := pow32 q - 1
    let total := pow32 (q*m)
    let ones := (total-1)/slope
    let ramp := (m*total + 1 - (ones+total))/slope
    let square := if q=lo then q else 0
    (((q+lo)*ones+ramp-square) <<< (32*(q*lo-A)))

def tree (A T Q s : Nat) : Nat → Nat
  | 0 => if s≤Q then row A T s else 0
  | h+1 => if Q<s then 0 else tree A T Q s h + tree A T Q (s+2^h) h

end LocalCompute
