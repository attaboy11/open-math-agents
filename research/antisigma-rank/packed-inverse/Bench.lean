import Newton

def main : IO Unit := do
  for b in [0,1,31,256,4096,65536,1048576,2097152] do
    let D := 2*((2^b - 1)/7) + 1
    let base := 2^b
    let start ← IO.monoNanosNow
    let inv := LowBitInverse.inverse D b
    let check := D*inv%base == 1%base && inv<base
    let elapsed ← IO.monoNanosNow
    IO.println s!"{b} bits, check={check}, milliseconds={(elapsed-start)/1000000}"
