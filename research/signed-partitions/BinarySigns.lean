import Std

namespace SignedPartitions

/-- Truncated coefficients, including the constant. -/
abbrev Coeffs := List Int

/-- Multiply by 1 + e·X^w, discarding coefficients beyond the current length. -/
def addShift (a : Coeffs) (w : Nat) (e : Int) : Coeffs :=
  List.zipWith (fun u v => u + e*v) a (List.replicate w 0 ++ a)

/-- Multiply by (1+X^w)^r·(1-X^w)^(c-r). -/
def runSigns (a : Coeffs) (w c r : Nat) : Coeffs :=
  let b := (List.range r).foldl (fun v _ => addShift v w 1) a
  (List.range (c-r)).foldl (fun v _ => addShift v w (-1)) b

/-- The weights k·2^j up through 22, with multiplicities for 1 ≤ k ≤ 9. -/
def weights : List (Nat × Nat) :=
  [(1,1),(2,2),(3,1),(4,3),(5,1),(6,2),(7,1),(8,4),
   (9,1),(10,1),(12,2),(14,1),(16,4),(18,1),(20,1)]

def goodPrefix (a : Coeffs) (endAt : Nat) : Bool :=
  (a.take endAt).all (fun z => decide (z.natAbs ≤ 1))

/-- Explore each possible number of plus signs at this weight. Only currently
immutable coefficients are tested. -/
def admits (limit : Nat) (a : Coeffs) : List (Nat × Nat) → Bool
  | [] => goodPrefix a (limit+1)
  | (w,c)::rest =>
    (List.range (c+1)).any fun r =>
      let next := runSigns a w c r
      let stop := (rest.head?.map Prod.fst).getD (limit+1)
      goodPrefix next stop && admits limit next rest

def binarySignsFeasible (limit : Nat) : Bool :=
  admits limit (1 :: List.replicate limit 0) (weights.filter (fun g => decide (g.1 ≤ limit)))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 9000000 in
theorem binary_feasible_to_21 : binarySignsFeasible 21 = true := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 9000000 in
theorem binary_impossible_to_22 : binarySignsFeasible 22 = false := by decide

end SignedPartitions
