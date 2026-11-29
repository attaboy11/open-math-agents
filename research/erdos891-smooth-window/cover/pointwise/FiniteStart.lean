import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic

/-! The four small smooth-square centers in the 9r⁴ branch of Erdős 891. -/
namespace Erdos891Bounded
open ArithmeticFunction Finset
open scoped ArithmeticFunction.omega

private theorem small_centers {u v : ℕ} (hu : 0 < u)
    (small : 9*(2^u*3^v)^4 < 90000) : u ≤ 3 ∧ v ≤ 1 := by
  have hpos : 1 ≤ 3^v := Nat.one_le_pow v 3 (by decide)
  have htwo : 2^1 ≤ (2:ℕ)^u := Nat.pow_le_pow_right (by decide) hu
  constructor
  · by_contra! h
    have h4 : (2:ℕ)^4 ≤ 2^u := Nat.pow_le_pow_right (by decide) h
    have hr := Nat.mul_le_mul h4 hpos
    have hh := Nat.pow_le_pow_left hr 4
    norm_num at hh
    omega
  · by_contra! h
    have h2 : (3:ℕ)^2 ≤ 3^v := Nat.pow_le_pow_right (by decide) h
    have hr := Nat.mul_le_mul htwo h2
    have hh := Nat.pow_le_pow_left hr 4
    norm_num at hh
    omega

theorem fails144 : ¬ ∃ m ∈ Ico (144-3 : ℕ) (144+3), 3 ≤ ω m := by
  rintro ⟨m,hm,h⟩
  obtain ⟨lo,hi⟩ := mem_Ico.mp hm
  have bad : ∀ k : Fin 6, ¬ 3 ≤ ω (141+k.val) := by decide +kernel
  let k : Fin 6 := ⟨m-141,by omega⟩
  have he : 141+k.val=m := by dsimp [k]; omega
  exact bad k (he.symm ▸ h)

theorem small_window {M u v : ℕ} (hu : 0 < u) (shape : M=9*(2^u*3^v)^4)
    (small : M < 90000) (different : M ≠ 144) :
    ∃ m ∈ Ico (M-3) (M+3), 3 ≤ ω m := by
  subst M
  obtain ⟨hub,hvb⟩ := small_centers hu small
  have finite : ∀ a : Fin 4, ∀ b : Fin 2, let M := 9*(2^a.val*3^b.val)^4
      0<a.val → M<90000 → M≠144 → 3 ≤ ω (M-3) := by decide +kernel
  let a : Fin 4 := ⟨u,by omega⟩
  let b : Fin 2 := ⟨v,by omega⟩
  refine ⟨_,mem_Ico.mpr ⟨le_rfl,?_⟩,finite a b hu small different⟩
  omega

end Erdos891Bounded
