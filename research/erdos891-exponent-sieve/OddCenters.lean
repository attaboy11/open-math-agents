import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring

namespace SevenWindow

open ArithmeticFunction Finset
open scoped ArithmeticFunction.omega

/-- For the odd centers in the fourth-power family, the lower neighbor has
three coprime nontrivial factors. -/
theorem window_odd_center {M v : ℕ} (large : 90000 ≤ M) (shape : M = 9 * (3^v)^4) :
    ∃ m ∈ Ico (M-3) (M+3), 3 ≤ ω m := by
  let s := 3 * 9^v
  have hs : M = s^2 := by
    have h9 : (9:ℕ)^v = (3^v)^2 := by
      rw [show (9:ℕ) = 3^2 by decide, ← pow_mul, Nat.mul_comm 2 v, pow_mul]
    dsimp [s]
    rw [shape, h9]
    ring
  have hmod9 : (9:ℕ)^v % 8 = 1 := by
    simpa [Nat.ModEq] using ((by decide : 9 ≡ 1 [MOD 8]).pow v)
  have hmod : s % 8 = 3 := by
    dsimp [s]
    rw [Nat.mul_mod, hmod9]
  let k := s / 8
  have hsk : s = 8*k+3 := by dsimp [k]; omega
  have hk : 0 < k := by
    by_contra! hz
    have hk0 : k = 0 := by omega
    simp [hk0] at hsk
    simp [hs, hsk] at large
  let a := 4*k+1
  let b := 2*k+1
  have hab : a.Coprime b := by
    change a.gcd b = 1
    have h₁ := Nat.gcd_dvd_left a b
    have h₂ := Nat.gcd_dvd_right a b
    have hdiff := Nat.dvd_sub (dvd_mul_of_dvd_right h₂ 2) h₁
    rw [show 2*b-a=1 by dsimp [a,b]; omega] at hdiff
    exact Nat.eq_one_of_dvd_one hdiff
  have h2a : Nat.Coprime 2 a := Nat.prime_two.coprime_iff_not_dvd.mpr (by dsimp [a]; omega)
  have h2b : Nat.Coprime 2 b := Nat.prime_two.coprime_iff_not_dvd.mpr (by dsimp [b]; omega)
  have h8 : Nat.Coprime 8 (a*b) := (h2a.mul_right h2b).pow_left 3
  have hfac : M-1 = 8*(a*b) := by
    have hx : M = 8*(a*b)+1 := by
      rw [hs,hsk]
      dsimp [a,b]
      ring
    omega
  refine ⟨M-1,mem_Ico.mpr ⟨by omega,by omega⟩,?_⟩
  rw [hfac,cardDistinctFactors_mul h8,cardDistinctFactors_mul hab]
  have hpa := cardDistinctFactors_pos.mpr (show 1<a by dsimp [a]; omega)
  have hpb := cardDistinctFactors_pos.mpr (show 1<b by dsimp [b]; omega)
  have hp8 := cardDistinctFactors_pos.mpr (show 1<(8:ℕ) by decide)
  omega

end SevenWindow
