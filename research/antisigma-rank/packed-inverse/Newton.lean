import Mathlib.Data.Int.ModEq
import Mathlib.Tactic

namespace LowBitInverse

/-- Newton's update, reducing before multiplication to keep intermediate values small. -/
def update (D x m : ℤ) : ℤ :=
  (x * (2 - ((D % m) * x) % m)) % m

/-- The low-bit inverse at exactly the requested precision. Each recursive call
uses the ceiling of half the previous number of bits. -/
def invBits (D : ℤ) (b : ℕ) : ℤ :=
  if _h : b ≤ 1 then 1
  else update D (invBits D ((b+1)/2)) ((2:ℤ)^b)
termination_by b

private lemma trim (a m : ℤ) : a % m ≡ a [ZMOD m] := by simp [Int.ModEq]

private lemma update_congr (D x m : ℤ) : update D x m ≡ x*(2-D*x) [ZMOD m] := by
  have prod : (D % m)*x ≡ D*x [ZMOD m] := (trim D m).mul_right x
  exact (trim _ _).trans (((trim _ _).trans prod).sub_left 2 |>.mul_left x)

private lemma newton_square {D x m : ℤ} (h : D*x ≡ 1 [ZMOD m]) :
    D * (x*(2-D*x)) ≡ 1 [ZMOD m*m] := by
  obtain ⟨q,hq⟩ := Int.modEq_iff_dvd.mp h
  apply Int.modEq_iff_dvd.mpr
  refine ⟨q*q,?_⟩
  calc 1 - D*(x*(2-D*x)) = (1 - D*x)^2 := by ring
       _ = (m*m)*(q*q) := by rw [hq]; ring

theorem invBits_correct {D : ℤ} (odd : D ≡ 1 [ZMOD 2]) (b : ℕ) :
    D * invBits D b ≡ 1 [ZMOD (2:ℤ)^b] := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    rw [invBits]
    split_ifs with low
    · rcases (show b = 0 ∨ b = 1 by omega) with rfl|rfl
      · simp [Int.ModEq]
      · simpa using odd
    · let r := (b+1)/2
      have less : r < b := by dsimp [r]; omega
      have le : b ≤ r+r := by dsimp [r]; omega
      have divides : (2:ℤ)^b ∣ (2:ℤ)^r * 2^r := by
        rw [← pow_add]
        exact pow_dvd_pow _ le
      exact ((update_congr D (invBits D r) (2^b)).mul_left D).trans
        ((newton_square (ih r less)).of_dvd divides)

/-- Canonical natural representative in [0, 2^b), including b = 0. -/
def inverse (D b : ℕ) : ℕ := ((invBits D b) % ((2:ℤ)^b)).toNat

theorem inverse_modEq (D b : ℕ) (odd : D % 2 = 1) :
    D * inverse D b ≡ 1 [MOD 2^b] := by
  have hodd : (D:ℤ) ≡ 1 [ZMOD 2] := by
    apply (Int.natCast_modEq_iff (a := D) (n := 2) (b := 1)).mpr
    simpa [Nat.ModEq] using odd
  rw [← Int.natCast_modEq_iff]
  push_cast
  rw [inverse, Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))]
  exact ((trim (invBits D b) (2^b)).mul_left (D:ℤ)).trans (invBits_correct hodd b)

theorem inverse_lt (D b : ℕ) : inverse D b < 2^b := by
  unfold inverse
  have p : 0 < (2:ℤ)^b := by positivity
  have hi := Int.emod_lt_of_pos (invBits D b) p
  apply (Int.toNat_lt_of_ne_zero (by positivity : (2:ℕ)^b ≠ 0)).2
  exact_mod_cast hi

end LowBitInverse
#print axioms LowBitInverse.inverse_modEq
#print axioms LowBitInverse.inverse_lt
