import BipartiteSoundness

/-! Exact common-denominator row weights and voltage enclosures for integer certificates. -/

namespace ElectricalFlow.Scaling
open Finset

/-- Replacing division by a row sum with an exact LCM multiple preserves the ratio. -/
theorem lcm_ratio (W L Z : ℕ) (hL : 0 < L) (hZ : 0 < Z) (hz : Z ∣ L) :
    ((W*(L/Z):ℕ):ℚ)/L = (W:ℚ)/Z := by
  have hl : (L:ℚ) ≠ 0 := by exact_mod_cast hL.ne'
  have hp : (Z:ℚ) ≠ 0 := by exact_mod_cast hZ.ne'
  rw [Nat.cast_mul, Nat.cast_div hz hp]
  field_simp

/-- In encoded units B/L is the exact row mean of the integers q. -/
theorem encoded_mean {T : Type*} (s : Finset T) (v q : T → ℕ) (L Z : ℕ)
    (hL : 0 < L) (hZ : 0 < Z) (hz : Z ∣ L) :
    ((((L/Z)*(∑ t ∈ s,v t*q t)):ℕ):ℚ)/L =
    (∑ t ∈ s,(v t:ℚ)*q t)/Z := by
  rw [Nat.mul_comm (L/Z), lcm_ratio _ L Z hL hZ hz]
  push_cast
  rfl

/-- Bounding q on its support bounds the exact trial factor without inspecting individual edges. -/
theorem encoded_factor_lower {T : Type*} (s : Finset T) (v q : T → ℕ) (t : T)
    (D L Z hi : ℕ) (hD : 0 < D) (hL : 0 < L) (hZ : 0 < Z)
    (hz : Z ∣ L) (hzsum : Z = ∑ j ∈ s, v j) (ht : q t ≤ hi) :
    1-(hi:ℚ)/D ≤ 1+(((((L/Z)*(∑ j ∈ s,v j*q j)):ℕ):ℚ)-(q t:ℚ)*L)/(D*L) := by
  have hr : (0:ℚ) < L := by exact_mod_cast hL
  have hd : (0:ℚ) < D := by exact_mod_cast hD
  have hsum : (0:ℚ) < ∑ j ∈ s, (v j:ℚ) := by exact_mod_cast (hzsum ▸ hZ)
  have H := Interval.factor_lower s (fun j => (v j:ℚ)) (fun j => (q j:ℚ)) 0 hi D t
    (fun j _ => by positivity) (fun j _ => by positivity) (by exact_mod_cast ht) hsum hd
  rw [sub_zero] at H
  have hm := encoded_mean s v q L Z hL hZ hz
  have hzs : (Z:ℚ) = ∑ j ∈ s, (v j:ℚ) := by exact_mod_cast hzsum
  rw [hzs] at hm
  rw [← hm] at H
  convert H using 1
  field_simp

end ElectricalFlow.Scaling
