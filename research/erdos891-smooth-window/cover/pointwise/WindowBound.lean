import Pointwise
import FiniteStart

/-! Exact finite bound in the registered 9r⁴ branch of Erdős problem 891. -/
namespace Erdos891Bounded
open ArithmeticFunction Finset
open scoped ArithmeticFunction.omega

/-- In the full exponent box the window fails exactly at M=144. -/
theorem window_box_iff {M u v : ℕ} (shape : M=9*(2^u*3^v)^4)
    (hu : 0<u) (ub : u≤512) (vb : v≤512) :
    (∃ m ∈ Ico (M-3) (M+3), 3 ≤ ω m) ↔ M ≠ 144 := by
  constructor
  · rintro claim rfl; exact fails144 claim
  · intro h
    by_cases large : 90000 ≤ M
    · exact window512 large shape hu ub vb
    · exact small_window hu shape (by omega) h

/-- Every qualifying center below 9 times 2^2052 lies in the checked box. -/
theorem window_below_cutoff {M u v : ℕ} (shape : M=9*(2^u*3^v)^4) (hu : 0<u)
    (h : M < 9*((2:ℕ)^513)^4) :
    (∃ m ∈ Ico (M-3) (M+3), 3 ≤ ω m) ↔ M ≠ 144 := by
  let r := 2^u*3^v
  have hr : r < 2^513 := by
    by_contra! hh
    have := Nat.pow_le_pow_left hh 4
    change M=9*r^4 at shape
    omega
  have udep : (2:ℕ)^u ≤ r := Nat.le_mul_of_pos_right _ (by positivity)
  have vdep : (2:ℕ)^v ≤ r := (Nat.pow_le_pow_left (by decide : (2:ℕ)≤3) v).trans
    (Nat.le_mul_of_pos_left _ (by positivity))
  apply window_box_iff shape hu
  · by_contra! z; have := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) z; omega
  · by_contra! z; have := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) z; omega

set_option exponentiation.threshold 2100 in
/-- The bounded theorem in the positive-exponent convention of the registry. -/
theorem registered_branch_below {M a b : ℕ} (ha : 0<a) (_hb : 0<b)
    (hM : M=2^a*3^b) (ha4 : a%4=0) (hb4 : b%4=2)
    (small : M<9*2^2052) :
    (∃ m ∈ Ico (M-3) (M+3), 3 ≤ ω m) ↔ M≠144 := by
  obtain ⟨u,rfl⟩ : ∃ u, a=4*u := ⟨a/4,by omega⟩
  obtain ⟨v,rfl⟩ : ∃ v, b=4*v+2 := ⟨b/4,by omega⟩
  have shape : M=9*(2^u*3^v)^4 := by
    rw [hM,show 4*v+2=v*4+2 by omega,pow_add,mul_pow,←pow_mul,←pow_mul,
      Nat.mul_comm u 4, Nat.mul_comm v 4]
    ring
  apply window_below_cutoff shape (by omega)
  have id : ((2:ℕ)^513)^4 = 2^2052 := (pow_mul (2:ℕ) 513 4).symm
  rw [id]
  exact small

#print axioms registered_branch_below
end Erdos891Bounded
