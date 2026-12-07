import EulerBridge
import PackedEvaluation
import All

namespace AntisigmaPacked
open Finset

theorem sigma_six {i : ℕ} (hi : i≤59772320) :
    ArithmeticFunction.sigma 1 i ≤ 6*i := by
  rcases Nat.eq_zero_or_pos i with rfl|pos
  · simp
  · have h := AntisigmaSearch.sigmaPrimorialBound pos hi
    rw [← ArithmeticFunction.sigma_one_apply] at h
    omega

theorem sigma_lane {i : ℕ} (hi : i≤29886164) :
    ArithmeticFunction.sigma 1 i < half := by
  have h := sigma_six (i:=i) (by omega)
  change _ < 2147483648
  omega

theorem sigma_offset_lane {i d : ℕ} (hi : i≤29886160) (hd : d≤4) :
    ArithmeticFunction.sigma 1 (i+d) < half ∧
      ArithmeticFunction.sigma 1 i + i*d + d*(d+1)/2 < half := by
  refine ⟨sigma_lane (by omega), ?_⟩
  have h := sigma_six (i:=i) (by omega)
  have hid : i*d ≤ i*4 := Nat.mul_le_mul_left i hd
  have hds : d*(d+1) ≤ 4*5 := Nat.mul_le_mul hd (by omega)
  change _ < 2147483648
  omega

theorem sigma_pack_cast {R : Type*} [CommRing R] (N : ℕ) :
    ((pack (N+1) (fun i => ArithmeticFunction.sigma 1 i) : ℕ):R) =
      ∑ n ∈ Icc 1 N, (ArithmeticFunction.sigma 1 n:R)*(radix:R)^n := by
  rw [pack_sum]
  push_cast
  rw [← Finset.sum_subset (s₁:=Icc 1 N) (s₂:=range (N+1))
    (f:=fun i => ((2:R)^32)^i * (ArithmeticFunction.sigma 1 i:R)) ?_ ?_]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [mul_comm]
  · intro i hi
    exact mem_range.mpr (by have := (mem_Icc.mp hi).2; omega)
  · intro i hi hout
    have : i=0 := by
      simp only [mem_range] at hi
      simp only [mem_Icc,not_and] at hout
      omega
    simp [this]

theorem sigma_pack_nat_of_residue {N candidate:ℕ} (hN : N≤29886164)
    (small : candidate < radix^(N+1))
    (residue : (candidate:ZMod (radix^(N+1))) = ∑ n ∈ Icc 1 N,
      (ArithmeticFunction.sigma 1 n:ZMod (radix^(N+1)))*(radix:ZMod (radix^(N+1)))^n) :
    candidate = pack (N+1) (fun i => ArithmeticFunction.sigma 1 i) := by
  have hcap : pack (N+1) (fun i => ArithmeticFunction.sigma 1 i) < radix^(N+1) := by
    apply pack_bound
    intro i hi
    exact (sigma_lane (by omega)).trans (by decide : half < radix)
  rw [← sigma_pack_cast] at residue
  have he := congrArg ZMod.val residue
  simpa only [ZMod.val_natCast_of_lt small, ZMod.val_natCast_of_lt hcap] using he

theorem sigma_pack_nat_certified {N candidate : ℕ} (hN : N≤29886164)
    (small : candidate < radix^(N+1))
    (check : let R := ZMod (radix^(N+1))
      let x : R := radix
      (∑ i ∈ range (N+1), ((PowerSeries.pentagonalSeries ℤ).coeff i:R)*x^i) * (candidate:R) =
      -∑ i ∈ range (N+1), (i:R)*((PowerSeries.pentagonalSeries ℤ).coeff i:R)*x^i) :
    candidate = pack (N+1) (fun i => ArithmeticFunction.sigma 1 i) := by
  apply sigma_pack_nat_of_residue hN small
  exact PackedEuler.pentagonal_certify_sigma _ _ _ (AntisigmaEuler.radix_nilpotent _ _) check

#print axioms sigma_pack_nat_certified
#print axioms sigma_offset_lane
end AntisigmaPacked
