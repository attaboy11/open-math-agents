import OMAStatements.S_oeis_a239963

/-!
# Sharp obstructions for triangular primitive roots

We use the predicate in the registry formalization of Zhi-Wei Sun's
conjecture in OEIS A239963. At each witness prime p, every triangular
number in the indicated range has order dividing (p-1)/2 or (p-1)/5.
-/

namespace TriangularSharp

open OMA.S_oeis_a239963

-- Keep the exponents evaluated by the kernel below 256.
private def blockPow (g d : ℕ) := (g ^ 100) ^ (d / 100) * g ^ (d % 100)

private lemma shortPeriod {g p d : ℕ} (hd : 0 < d) (hsmall : d < p - 1)
    (h : blockPow g d % p = 1) : ¬ IsPrimitiveRootMod g p := by
  unfold blockPow at h
  rw [← pow_mul, ← pow_add, Nat.div_add_mod] at h
  intro hgen
  have hpow : (g : ZMod p) ^ d = 1 := by
    rw [← Nat.cast_pow, ← ZMod.natCast_mod, h, Nat.cast_one]
  have hdiv : orderOf (g : ZMod p) ∣ d := orderOf_dvd_iff_pow_eq_one.mpr hpow
  unfold IsPrimitiveRootMod at hgen
  rw [hgen] at hdiv
  exact (Nat.not_le.mpr hsmall) (Nat.le_of_dvd hd hdiv)

theorem prime1151 : Nat.Prime 1151 := by norm_num

theorem prime10391 : Nat.Prime 10391 := by norm_num

set_option maxRecDepth 8192 in
theorem lower1151 (k : ℕ) (hpos : 0 < k) (hlt : k < 18) :
    ¬ IsPrimitiveRootMod (k * (k + 1) / 2) 1151 := by
  have cert : ∀ i : Fin 17,
      let g := (i.val + 1) * (i.val + 1 + 1) / 2
      blockPow g 575 % 1151 = 1 ∨ blockPow g 230 % 1151 = 1 := by decide
  have h := cert ⟨k-1, by omega⟩
  change blockPow ((k-1+1)*((k-1+1)+1)/2) 575 % 1151 = 1 ∨
    blockPow ((k-1+1)*((k-1+1)+1)/2) 230 % 1151 = 1 at h
  rw [Nat.sub_add_cancel hpos] at h
  rcases h with h | h
  · exact shortPeriod (d := 575) (by decide) (by decide) h
  · exact shortPeriod (d := 230) (by decide) (by decide) h

set_option maxRecDepth 8192 in
theorem lower10391 (k : ℕ) (hpos : 0 < k) (hlt : k < 19) :
    ¬ IsPrimitiveRootMod (k * (k + 1) / 2) 10391 := by
  have cert : ∀ i : Fin 18,
      let g := (i.val + 1) * (i.val + 1 + 1) / 2
      blockPow g 5195 % 10391 = 1 ∨ blockPow g 2078 % 10391 = 1 := by decide
  have h := cert ⟨k-1, by omega⟩
  change blockPow ((k-1+1)*((k-1+1)+1)/2) 5195 % 10391 = 1 ∨
    blockPow ((k-1+1)*((k-1+1)+1)/2) 2078 % 10391 = 1 at h
  rw [Nat.sub_add_cancel hpos] at h
  rcases h with h | h
  · exact shortPeriod (d := 5195) (by decide) (by decide) h
  · exact shortPeriod (d := 2078) (by decide) (by decide) h

end TriangularSharp
