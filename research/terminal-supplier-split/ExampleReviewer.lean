import Mathlib.Data.Nat.Basic
import Mathlib.Tactic

namespace Reviewer4095

private def seed := 3^4095+1

/-- Check the entire possible range of Mersenne exponents without factoring the seed. -/
theorem complete_scan :
    ((List.range 6492).filter (fun k => 2 ≤ k ∧ seed % (2^k-1) = 0)) = [3,5,7,13] := by
  set_option maxRecDepth 100000 in
  set_option maxHeartbeats 0 in
  decide +kernel

theorem exactly_four {k : Nat} (hk : 2 ≤ k) :
    (2^k-1 ∣ seed) ↔ k=3 ∨ k=5 ∨ k=7 ∨ k=13 := by
  constructor
  · intro hd
    have hpow := Nat.le_of_dvd (show 0 < seed by decide +kernel) hd
    have hb : k < 6492 := by
      by_contra! hbig
      have hh := Nat.pow_le_pow_right (by decide : 0<2) hbig
      have lim : seed < 2^6492-1 := by decide +kernel
      omega
    have hm : k ∈ ((List.range 6492).filter (fun j => 2 ≤ j ∧ seed % (2^j-1)=0)) :=
      List.mem_filter.mpr ⟨List.mem_range.mpr hb, by simp [hk, Nat.mod_eq_zero_of_dvd hd]⟩
    rw [complete_scan] at hm
    simpa using hm
  · rintro (rfl|rfl|rfl|rfl) <;> decide +kernel

#print axioms exactly_four

end Reviewer4095
