import Mathlib.Data.Nat.Squarefree
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

namespace BealResidueFamily

/-- A single arbitrarily large exponent works simultaneously for every natural base
and every squarefree modulus through K, without any coprimality restriction. -/
theorem common_power {K T : ℕ} :
    ∃ E : ℕ, T < E ∧ ∀ m ≤ K, Squarefree m → ∀ a : ℕ, a^E ≡ a [MOD m] := by
  let L := K.factorial * (T+1)
  have Lplus : 0 < L := Nat.mul_pos (Nat.factorial_pos _) (by omega)
  have bound : T < L+1 := by
    have := Nat.le_mul_of_pos_left (T+1) (Nat.factorial_pos K)
    omega
  refine ⟨L+1,bound,?_⟩
  intro m hm square a
  have le := Nat.le_self_pow (show L+1≠0 by omega) a
  apply Nat.ModEq.symm
  apply (Nat.modEq_iff_dvd' le).mpr
  by_cases eq : a^(L+1)-a=0
  · simp [eq]
  rw [← Nat.prod_primeFactors_of_squarefree square]
  apply (Nat.prod_primeFactors_dvd_iff eq).mpr
  intro p hp
  obtain ⟨prime, div, _⟩ := Nat.mem_primeFactors.mp hp
  have pp := prime.two_le
  have pm := Nat.le_of_dvd (Nat.pos_of_ne_zero square.ne_zero) div
  have f : p-1 ∣ L := dvd_mul_of_dvd_left (Nat.dvd_factorial (by omega) (by omega)) _
  have : Fact p.Prime := ⟨prime⟩
  have modp : (a : ZMod p)^(L+1) = (a : ZMod p) := by
    by_cases az : (a : ZMod p) = 0
    · simp [az]
    obtain ⟨u,hu⟩ := f
    rw [pow_succ,hu,pow_mul,ZMod.pow_card_sub_one_eq_one az,one_pow,one_mul]
  have cong : a ≡ a^(L+1) [MOD p] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simpa using modp.symm
  exact Nat.mem_primeFactors.mpr ⟨prime,(Nat.modEq_iff_dvd' le).mp cong,eq⟩

/-- In particular every finite squarefree screen admits a common large exponent
for every additive triple, even if a tested prime divides one of its bases. -/
theorem additive_triples_pass {K T : ℕ} :
    ∃ E : ℕ, T < E ∧ ∀ m ≤ K, Squarefree m →
      ∀ a b : ℕ, a^E+b^E ≡ (a+b)^E [MOD m] := by
  obtain ⟨E,bound,h⟩ := common_power (K := K) (T := T)
  exact ⟨E,bound,fun m hm sq a b => ((h m hm sq a).add (h m hm sq b)).trans (h m hm sq (a+b)).symm⟩

#print axioms common_power
#print axioms additive_triples_pass
end BealResidueFamily
