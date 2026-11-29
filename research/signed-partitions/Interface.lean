import BinarySigns
namespace SignedPartitions

/-- There is an admissible number of positive binary factors at each weight.
Later factors have zero coefficients in degrees strictly below their weights. -/
def Compatible (limit : Nat) (a : Coeffs) : List (Nat × Nat) → Prop
  | [] => goodPrefix a (limit+1)
  | (w,c)::rest =>
    ∃ r, r ≤ c ∧
      goodPrefix (runSigns a w c r) ((rest.head?.map Prod.fst).getD (limit+1)) ∧
      Compatible limit (runSigns a w c r) rest

theorem admits_iff (limit : Nat) (a : Coeffs) (groups : List (Nat × Nat)) :
    admits limit a groups = true ↔ Compatible limit a groups := by
  induction groups generalizing a with
  | nil => rfl
  | cons wc rest ih =>
    obtain ⟨w,c⟩ := wc
    simp [admits, Compatible, List.any_eq_true, Nat.lt_succ_iff, ih]

theorem no_compatible_binary_signs :
    ¬ Compatible 22 (1 :: List.replicate 22 0) weights := by
  intro h
  have h' := (admits_iff _ _ _).2 h
  have clean : weights.filter (fun g => decide (g.1 ≤ 22)) = weights := by decide
  have no := binary_impossible_to_22
  unfold binarySignsFeasible at no
  rw [clean, h'] at no
  contradiction

end SignedPartitions
