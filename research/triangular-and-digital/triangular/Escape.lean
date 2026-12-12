import Optimal

/-!
# Why any fixed triangular index bound eventually fails
The upper certificate is finite. For each proposed bound B we construct
arbitrarily large primes where every one of those B candidates is a square.
This uses the Mathlib proofs of quadratic reciprocity and the infinitude
of primes congruent to 1 modulo a given positive number.
-/
namespace TriangularBound
open OMA.S_oeis_a239963

theorem divisor_square {p M : ℕ} (hp : Nat.Prime p) 
    (hm : p ≡ 1 [MOD 8*M]) (g : ℕ) (hg : g ∣ M) : IsSquare (g : ZMod p) := by
  let factP : Fact (Nat.Prime p) := ⟨hp⟩
  have h8 : p % 8 = 1 := hm.of_dvd (dvd_mul_right 8 M)
  induction g using Nat.recOnMul with
  | zero => simp
  | one => simp
  | prime q hq =>
    let factQ : Fact (Nat.Prime q) := ⟨hq⟩
    by_cases e : q = 2
    · rw [e, Nat.cast_ofNat]
      exact (ZMod.exists_sq_eq_two_iff (by omega)).mpr (Or.inl h8)
    apply (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (by omega) e).mpr
    have hqmod : p ≡ 1 [MOD q] := hm.of_dvd (hg.trans (dvd_mul_left M 8))
    rw [(ZMod.natCast_eq_natCast_iff p 1 q).mpr hqmod, Nat.cast_one]
    exact IsSquare.one
  | mul a b ha hb =>
    rw [Nat.cast_mul]
    exact (ha ((dvd_mul_right a b).trans hg)).mul (hb ((dvd_mul_left b a).trans hg))

theorem square_obstruction {p g : ℕ} (hp : Nat.Prime p) (large : 3 < p)
    (sq : IsSquare (g : ZMod p)) : ¬ IsPrimitiveRootMod g p := by
  let factP : Fact (Nat.Prime p) := ⟨hp⟩
  intro hyp
  unfold IsPrimitiveRootMod at hyp
  obtain ⟨x,hx⟩ := sq
  rw [hx] at hyp
  by_cases hzero : x = 0
  · rw [hzero, zero_mul, orderOf_zero] at hyp
    omega
  have ho := hp.odd_of_ne_two (by omega)
  have pow : (x*x)^((p-1)/2) = 1 := by
    rw [← sq, ← pow_mul, show 2*((p-1)/2)=p-1 by obtain ⟨t,ht⟩ := ho; omega]
    exact ZMod.pow_card_sub_one_eq_one hzero
  have d := orderOf_dvd_iff_pow_eq_one.mpr pow
  rw [hyp] at d
  have := Nat.le_of_dvd (by omega) d
  omega

private theorem triangular_dvd {k B : ℕ} (pos : 0 < k) (small : k ≤ B) :
    k*(k+1)/2 ∣ (B+1).factorial := by
  apply (Nat.div_dvd_of_dvd (even_iff_two_dvd.mp (Nat.even_mul_succ_self k))).trans
  apply Dvd.dvd.trans _ (Nat.factorial_dvd_factorial (Nat.succ_le_succ small))
  rw [Nat.factorial_succ, mul_comm k (k+1)]
  exact mul_dvd_mul_left _ (Nat.dvd_factorial pos le_rfl)

theorem exclude_progression (B p : ℕ) (hp : Nat.Prime p) (large : 3 < p)
    (hm : p ≡ 1 [MOD 8*(B+1).factorial]) :
    ∀ k : ℕ, 0 < k → k ≤ B → ¬ IsPrimitiveRootMod (k*(k+1)/2) p := by
  intro k hk hB
  exact square_obstruction hp large (divisor_square hp hm _ (triangular_dvd hk hB))

theorem unbounded (B N : ℕ) :
    ∃ p : ℕ, p.Prime ∧ N < p ∧ 3 < p ∧ B*(B+1)/2 < p ∧ ¬ Found p B := by
  obtain ⟨p,hp,hgt,hm⟩ := Nat.exists_prime_gt_modEq_one
    (N+3+B*(B+1)/2) (show 8*(B+1).factorial ≠ 0 by positivity)
  refine ⟨p,hp,by omega,by omega,by omega,?_⟩
  rintro ⟨k,hk,hB,_,hgen⟩
  exact exclude_progression B p hp (by omega) hm k hk hB hgen

#print axioms divisor_square
#print axioms exclude_progression
#print axioms unbounded
end TriangularBound
