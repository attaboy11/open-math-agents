import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.ModEq

namespace SevenWindow

open ArithmeticFunction Finset
open scoped ArithmeticFunction.omega

private theorem seventeen_mod64 (e : ℕ) :
    17^e % 64 = 1 + 16*(e%4) := by
  induction e with
  | zero => decide
  | succ e ih => rw [pow_succ, Nat.mul_mod, ih]; omega

private theorem cofactor17 {q : ℕ} (hq : 1 < q) (hd : 17 ∣ q)
    (hne : ∀ e : ℕ, q ≠ 17^e) : 2 ≤ ω q := by
  by_contra! hbad
  have hp := cardDistinctFactors_pos.mpr hq
  obtain ⟨p, e, hpr, _, hpow⟩ := (isPrimePow_nat_iff q).mp
    (cardDistinctFactors_eq_one_iff.mp (show ω q = 1 by omega))
  have h17 : Nat.Prime 17 := by decide
  have eq : 17 = p := (Nat.prime_dvd_prime_iff_eq h17 hpr).mp
    (h17.dvd_of_dvd_pow (hpow ▸ hd))
  exact hne e (by rw [← hpow, ← eq])

/-- For the two classes ±2 modulo 17, choose the even neighbor divisible by 17.
Its odd cofactor cannot be a pure power of 17 under the stated restrictions. -/
theorem window_seventeen {M : ℕ} (large : 48 < M) (h16 : 16 ∣ M)
    (hgap : 32 ∣ M → 128 ∣ M) (h5 : ¬5 ∣ M) (res : M%17=2 ∨ M%17=15) :
    ∃ m ∈ Ico (M-3) (M+3), 3 ≤ ω m := by
  have h2 := cardDistinctFactors_pos.mpr (show 1 < (2:ℕ) by decide)
  rcases res with hminus | hplus
  · let q := M/2-1
    have fac : M-2 = 2*q := by dsimp [q]; omega
    have odd : ¬2 ∣ q := by dsimp [q]; omega
    have hq : 2 ≤ ω q := by
      apply cofactor17 (by dsimp [q]; omega) (by dsimp [q]; omega)
      intro e he
      have hm : 17^e % 16 = 1 := by
        simpa [Nat.ModEq] using ((by decide : 17 ≡ 1 [MOD 16]).pow e)
      dsimp [q] at he
      omega
    refine ⟨M-2, mem_Ico.mpr ⟨by omega,by omega⟩,?_⟩
    rw [fac,cardDistinctFactors_mul ((Nat.prime_two.coprime_iff_not_dvd).mpr odd)]
    omega
  · let q := M/2+1
    have fac : M+2 = 2*q := by dsimp [q]; omega
    have odd : ¬2 ∣ q := by dsimp [q]; omega
    have hq : 2 ≤ ω q := by
      apply cofactor17 (by dsimp [q]; omega) (by dsimp [q]; omega)
      intro e he
      dsimp [q] at he
      have hm : 17^e % 16 = 1 := by
        simpa [Nat.ModEq] using ((by decide : 17 ≡ 1 [MOD 16]).pow e)
      have h128 := hgap (by omega)
      have h64 := seventeen_mod64 e
      have he4 : 4 ∣ e := by omega
      obtain ⟨k,rfl⟩ := he4
      have hm5 : (17:ℕ)^(4*k) % 5 = 1 := by
        rw [pow_mul]
        simpa [Nat.ModEq] using ((by decide : (17:ℕ)^4 ≡ 1 [MOD 5]).pow k)
      omega
    refine ⟨M+2, mem_Ico.mpr ⟨by omega,by omega⟩,?_⟩
    rw [fac,cardDistinctFactors_mul ((Nat.prime_two.coprime_iff_not_dvd).mpr odd)]
    omega

end SevenWindow

#print axioms SevenWindow.window_seventeen
