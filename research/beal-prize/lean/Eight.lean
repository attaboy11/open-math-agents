import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Tactic.NormNum

namespace BealJacobi

private theorem power_mod_eight {u : ℕ} (hs : u ^ 2 ≡ 1 [MOD 8]) (k : ℕ) :
    u ^ k % 8 = if k % 2 = 0 then 1 else u % 8 := by
  have ht : (u ^ 2) ^ (k / 2) ≡ 1 [MOD 8] := by simpa using hs.pow (k / 2)
  have h : k = 2 * (k / 2) + k % 2 := by omega
  calc
    u ^ k % 8 = ((u ^ 2) ^ (k / 2) * u ^ (k % 2)) % 8 := by
      conv_lhs => rw [h, pow_add, pow_mul]
    _ = (1 * u ^ (k % 2)) % 8 := ht.mul_right _
    _ = _ := by
      rcases (show k % 2 = 0 ∨ k % 2 = 1 by omega) with he | ho
      · simp [he]
      · simp [ho]

/-- For these base residues the two odd-base exponents must both be even. -/
theorem even_middle_and_right {A B C x y z : ℕ} (hA : 2 ∣ A)
    (hB : B % 8 = 3 ∨ B % 8 = 5) (hC : C % 8 = 7) (hx : 3 ≤ x)
    (eqn : A^x + B^y = C^z) : Even y ∧ Even z := by
  have hAX : A^x % 8 = 0 := by
    obtain ⟨a, ha⟩ := hA
    have ex : x = 3 + (x - 3) := by omega
    rw [ex, pow_add, ha, mul_pow]
    exact Nat.mod_eq_zero_of_dvd ⟨a^3 * (2*a)^(x-3), by simp [Nat.mul_assoc]⟩
  have bs : B^2 ≡ 1 [MOD 8] := by
    change B ^ 2 % 8 = 1
    rw [Nat.pow_mod]
    rcases hB with h | h <;> rw [h]
  have cs : C^2 ≡ 1 [MOD 8] := by
    change C ^ 2 % 8 = 1
    rw [Nat.pow_mod, hC]
  have eq8 := congrArg (fun v : ℕ => v % 8) eqn
  change (A^x + B^y) % 8 = C^z % 8 at eq8
  rw [Nat.add_mod, hAX, Nat.zero_add, Nat.mod_mod,
    power_mod_eight bs, power_mod_eight cs, hC] at eq8
  rw [Nat.even_iff, Nat.even_iff]
  split_ifs at eq8 <;> omega

theorem even_middle {A B C x y z : ℕ} (hA : 2 ∣ A)
    (hB : B % 8 = 3 ∨ B % 8 = 5) (hC : C % 8 = 7) (hx : 3 ≤ x)
    (eqn : A^x + B^y = C^z) : Even y :=
  (even_middle_and_right hA hB hC hx eqn).1

end BealJacobi
