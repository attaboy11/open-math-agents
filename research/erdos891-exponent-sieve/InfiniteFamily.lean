import ExponentWindow
/-! A rectangular family invisible to the previous modulus-2520 filter. -/
namespace SevenWindow
open scoped ArithmeticFunction.omega

/-- Every center in this two-parameter family has a witness at M-1. -/
theorem previous_survivor_family (i j : ℕ) :
    let u := 605+27720*i
    let v := 544+27720*j
    let M := 9*(2^u*3^v)^4
    3 ≤ ω (M-1) := by
  let u := 605+27720*i
  let v := 544+27720*j
  let M := 9*(2^u*3^v)^4
  change 3 ≤ ω (M-1)
  have common : 11 ∣ (2*u).gcd (2*v+1) := by
    apply Nat.dvd_gcd
    · exact ⟨110+5040*i,by dsimp [u]; omega⟩
    · exact ⟨99+5040*j,by dsimp [v]; omega⟩
  have hu : 4 ≤ u := by dsimp [u]; omega
  have gpos : 0 < (2*u).gcd (2*v+1) := Nat.gcd_pos_of_pos_left _ (by omega)
  have two : 16 ≤ 2^u := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hu
  have r : 16 ≤ 2^u*3^v := two.trans (Nat.le_mul_of_pos_right _ (by positivity))
  have four := Nat.pow_le_pow_left r 4
  have big : 90000 ≤ M := by dsimp [M]; omega
  exact (three_left_witnesses big rfl (show 0 < u by omega)).1
    (by have := Nat.le_of_dvd gpos common; omega)
end SevenWindow
#print axioms SevenWindow.previous_survivor_family
