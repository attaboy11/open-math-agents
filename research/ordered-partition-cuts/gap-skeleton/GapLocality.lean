import Mathlib.Algebra.Group.Basic
import Mathlib.Data.List.Basic

/-! Local pair-cost identities underlying the ordered-composition gap census.
Use zero as an end marker and set its incident costs to zero for open rows. -/
namespace OrderedPartition.GapLocality

variable {A : Type*} [AddCommMonoid A]

def pathCost (c : Nat → Nat → A) (prior : Nat) : List Nat → A
  | [] => c prior 0
  | z :: rest => c prior z + pathCost c z rest

def preceding (prior : Nat) : List Nat → Nat
  | [] => prior
  | z :: zs => preceding z zs

def following : List Nat → Nat
  | [] => 0
  | z :: _ => z

/-- Contracting any double one removes exactly one unit-to-unit edge cost. -/
theorem contract_one (c : Nat → Nat → A) (prior : Nat) (before after : List Nat) :
    pathCost c prior (before ++ 1::1::after) =
      c 1 1 + pathCost c prior (before ++ 1::after) := by
  induction before generalizing prior with
  | nil => simp [pathCost, add_left_comm]
  | cons z rest ih =>
    simp only [List.cons_append, pathCost, ih]
    ac_rfl

/-- A run of arbitrary positive length removes one equal edge per excess unit. -/
theorem contract_run (c : Nat → Nat → A) (prior excess : Nat) (before after : List Nat) :
    pathCost c prior (before ++ (List.replicate (excess+1) 1 ++ after)) =
      excess • c 1 1 + pathCost c prior (before ++ 1::after) := by
  induction excess with
  | zero => simp
  | succ e ih =>
    calc
      _ = c 1 1 + pathCost c prior (before ++ (List.replicate (e+1) 1 ++ after)) := by
        simpa only [List.replicate_succ, List.cons_append] using
          (contract_one c prior before (List.replicate e 1 ++ after))
      _ = c 1 1 + (e • c 1 1 + pathCost c prior (before ++ 1::after)) := by rw [ih]
      _ = _ := by rw [succ_nsmul]; ac_rfl

/-- Splitting one part preserves every pair cost outside its immediate neighbors. -/
theorem split_part (c : Nat → Nat → A) (prior b x y : Nat) (before after : List Nat) :
    pathCost c prior (before ++ x::y::after) +
        (c (preceding prior before) b + c b (following after)) =
      pathCost c prior (before ++ b::after) +
        (c (preceding prior before) x + c x y + c y (following after)) := by
  induction before generalizing prior with
  | nil => cases after <;> simp [pathCost, following, preceding] <;> ac_rfl
  | cons z rest ih =>
    simp only [List.cons_append,pathCost,preceding,add_assoc]
    have h := ih z
    simp only [add_assoc] at h
    rw [h]

#print axioms contract_one
#print axioms contract_run
#print axioms split_part
end OrderedPartition.GapLocality
