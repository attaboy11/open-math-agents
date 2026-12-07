import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! Exact division formula for the normalized weight after one adjacent merge. -/
namespace OrderedPartition.GapLocality

def denominator (parts : List Nat) : Nat := (parts.map Nat.factorial).prod

theorem join_denominator (before after : List Nat) (a b : Nat) :
    denominator (before ++ (a+b)::after) =
      (a+b).choose a * denominator (before ++ a::b::after) := by
  simp only [denominator,List.map_append,List.prod_append,List.map_cons,List.prod_cons]
  rw [Nat.choose_symm_add, ←Nat.add_choose_mul_factorial_mul_factorial a b]
  ac_rfl

def weight (scale : ℚ) (parts : List Nat) : ℚ := scale / denominator parts

theorem join_weight (scale : ℚ) (before after : List Nat) (a b : Nat) :
    weight scale (before ++ (a+b)::after) =
      weight scale (before ++ a::b::after) / (a+b).choose a := by
  rw [weight,weight,join_denominator,Nat.cast_mul,div_div, mul_comm]

#print axioms join_denominator
#print axioms join_weight
end OrderedPartition.GapLocality
