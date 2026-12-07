import Newton

namespace LowBitInverse

def modulus (b : ℕ) : ℤ := Int.ofNat (1 <<< b)

theorem modulus_eq (b : ℕ) : modulus b = (2:ℤ)^b := by
  simp [modulus, Nat.one_shiftLeft]

/-- Structural-depth Newton loop permits kernel reduction at large widths. -/
def rounds (D : ℤ) (bits : ℕ) : ℕ → ℤ
  | 0 => 1
  | t+1 => update D (rounds D bits t) (modulus (min bits (2^(t+1))))

def fast (D bits : ℕ) : ℕ :=
  ((rounds D bits (bits.log2+1)) % modulus bits).toNat

private lemma trim (a m : ℤ) : a % m ≡ a [ZMOD m] := by simp [Int.ModEq]

private lemma update_square {D x m n : ℤ} (h : D*x ≡ 1 [ZMOD m]) (d : n ∣ m*m) :
    D*update D x n ≡ 1 [ZMOD n] := by
  have hprod : (D%n)*x ≡ D*x [ZMOD n] := (trim D n).mul_right x
  have u : update D x n ≡ x*(2-D*x) [ZMOD n] :=
    (trim _ _).trans (((trim _ n).trans hprod).sub_left 2 |>.mul_left x)
  apply (u.mul_left D).trans
  apply Int.ModEq.of_dvd d
  obtain ⟨q,hq⟩ := Int.modEq_iff_dvd.mp h
  apply Int.modEq_iff_dvd.mpr
  refine ⟨q*q,?_⟩
  calc 1 - D*(x*(2-D*x)) = (1 - D*x)^2 := by ring
       _ = (m*m)*(q*q) := by rw [hq]; ring

theorem rounds_modEq (D : ℤ) (bits t : ℕ) (odd : D ≡ 1 [ZMOD 2]) :
    D*rounds D bits t ≡ 1 [ZMOD (2:ℤ)^(min bits (2^t))] := by
  induction t with
  | zero =>
    by_cases b : bits=0
    · simp [rounds,b,Int.ModEq]
    · have s : (1:ℕ) ≤ bits := by omega
      simpa [rounds,min_eq_right s] using odd
  | succ t ih =>
    simp only [rounds,modulus_eq]
    apply update_square ih
    rw [← pow_add]
    apply pow_dvd_pow
    rw [pow_succ]
    omega

theorem fast_modEq (D b : ℕ) (odd : D%2 = 1) :
    D * fast D b ≡ 1 [MOD 2^b] := by
  have odd' : (D:ℤ) ≡ 1 [ZMOD 2] := by
    apply (Int.natCast_modEq_iff (a := D) (b := 1) (n := 2)).mpr
    simpa [Nat.ModEq] using odd
  have le : b ≤ 2^(b.log2+1) := by
    by_cases z : b=0
    · simp [z]
    · exact Nat.le_of_lt ((Nat.log2_lt z).mp (Nat.lt_succ_self _))
  have main := rounds_modEq D b (b.log2+1) odd'
  rw [min_eq_left le] at main
  rw [← Int.natCast_modEq_iff]
  push_cast
  rw [fast,modulus_eq, Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))]
  exact ((trim _ _).mul_left (D:ℤ)).trans main

theorem fast_eq_inverse (D b : ℕ) (odd : D%2 = 1) : fast D b = inverse D b := by
  have eq := (fast_modEq D b odd).mul_right (inverse D b)
  have inv := (inverse_modEq D b odd).mul_left (fast D b)
  have swap : D*fast D b*inverse D b = fast D b*(D*inverse D b) := by ac_rfl
  rw [swap,one_mul] at eq
  rw [mul_one] at inv
  have lt : fast D b < 2^b := by
    unfold fast
    rw [modulus_eq]
    apply (Int.toNat_lt_of_ne_zero (by positivity : (2:ℕ)^b ≠ 0)).2
    push_cast
    exact Int.emod_lt_of_pos _ (by positivity)
  exact (inv.symm.trans eq).eq_of_lt_of_lt lt (inverse_lt _ _)

end LowBitInverse
#print axioms LowBitInverse.fast_modEq
#print axioms LowBitInverse.fast_eq_inverse
