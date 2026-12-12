import OMAStatements.S_oeis_a239963

/-!
A finite, sharp-index version of Zhi-Wei Sun's conjecture, OEIS A239963.
The registry's order predicate is unchanged. Each odd number is certified
by a proper divisor or by a triangular primitive root. The latter uses
Mathlib's prime-divisor test for exact multiplicative order.
-/
namespace TriangularBound
open OMA.S_oeis_a239963

def Found (p limit : ℕ) : Prop :=
  ∃ k : ℕ, 0 < k ∧ k ≤ limit ∧ k * (k + 1) / 2 < p ∧ IsPrimitiveRootMod (k * (k + 1) / 2) p

private def power (g d : ℕ) := (g ^ 100) ^ (d / 100) * g ^ (d % 100)

private theorem power_eq (g d : ℕ) : power g d = g ^ d := by
  unfold power
  rw [← pow_mul, ← pow_add, Nat.div_add_mod]

private def test (p k limit : ℕ) : Bool :=
  let g := k*(k+1)/2
  decide (1 < k ∧ k < p) &&
   (decide (k ∣ p) ||
    (decide (k ≤ limit ∧ g < p ∧ power g (p-1) % p = 1) &&
     (p-1).primeFactorsList.all (fun q => decide (power g ((p-1)/q) % p ≠ 1))))

private theorem sound {p k limit : ℕ} (hp : Nat.Prime p) (ht : test p k limit = true) :
    Found p limit := by
  simp only [test, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true] at ht
  obtain ⟨⟨hk,hlt⟩,div|⟨⟨hlimit,hsmall,full⟩,short⟩⟩ := ht
  · rcases hp.eq_one_or_self_of_dvd k div with h|h <;> omega
  refine ⟨k,by omega,hlimit,hsmall,?_⟩
  have hpos := hp.one_lt
  unfold IsPrimitiveRootMod
  apply orderOf_eq_of_pow_and_pow_div_prime (by omega)
  · rw [power_eq] at full
    rw [← Nat.cast_pow, ← ZMod.natCast_mod, full, Nat.cast_one]
  · intro q hq hd he
    have base := short q ((Nat.mem_primeFactorsList (by omega)).mpr ⟨hq,hd⟩)
    rw [power_eq] at base
    rw [← Nat.cast_pow, ← Nat.cast_one (R := ZMod p)] at he
    apply base
    have e := (ZMod.natCast_eq_natCast_iff _ _ _).mp he
    unfold Nat.ModEq at e
    rwa [Nat.mod_eq_of_lt hpos] at e
