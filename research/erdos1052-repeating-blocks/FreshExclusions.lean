import Mathlib

/-!
# Excluded subprogressions for the ternary core of Erdős 1052

Independent partial result for H3 of AaronChapman's reduction #219757.
Credit to AlfredMelson's fresh_forbidden and feasible_obstructions, chrisneeley's
note #203130 and adammcarter's exclusion work. This combines our December 7
odd-multiple, support, reciprocity and Dirichlet lemmas with an arbitrary
odd modulus and a modular inverse on the odd part of the exponent.
The statement below does not assume that a clean exponent exists in a given class.
-/

namespace UnitaryCore
open Finset

theorem odd_multiple {d t : ℕ} (ht : Odd t) : 1+3^d ∣ 1+3^(d*t) := by
  simpa only [one_pow, ← pow_mul] using ht.nat_add_dvd_pow_add_pow 1 (3^d)

structure Hyp (e a : ℕ) (S : Finset ℕ) : Prop where
  primes : ∀ p ∈ S, p.Prime
  core : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 3 → p ∣ 1+3^e → p ∈ S
  eqn : (1+2^a)*(1+3^e)*(∏ p ∈ S, (1+p)) = 2^(a+1)*3^e*(∏ p ∈ S, p)

theorem Hyp.seed {e a d t p : ℕ} {S : Finset ℕ} (H : Hyp e a S)
    (he : e=d*t) (ht : Odd t) (hp : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3)
    (div : p ∣ 1+3^d) : p ∈ S :=
  H.core p hp h2 h3 (he ▸ div.trans (odd_multiple ht))

theorem Hyp.obstruction {e a d t q : ℕ} {S T : Finset ℕ} (H : Hyp e a S)
    (he : e=d*t) (ht : Odd t) (hq : q.Prime)
    (h2 : (q*q).Coprime 2) (h3 : (q*q).Coprime 3) (hT : T ⊆ S)
    (bad : q*q ∣ (1+3^d) * (∏ n ∈ T, (1+n))) : False := by
  have hh : 1+3^d ∣ 1+3^e := he ▸ odd_multiple ht
  have hd : q*q ∣ 2^(a+1)*3^e*(∏ n ∈ S, n) := by
    rw [← H.eqn]
    exact bad.trans (Nat.mul_dvd_mul (dvd_mul_of_dvd_right hh _)
      (Finset.prod_dvd_prod_of_subset T S (fun n : ℕ => 1+n) hT))
  have hs := ((h2.pow_right (a+1)).mul_right (h3.pow_right e)).dvd_of_dvd_mul_left hd
  have sq : Squarefree (∏ p ∈ S, p) := by
    apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro p hp r hr hn
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (H.primes _ hp) (H.primes _ hr)).mpr hn)
    · exact fun p hp => (H.primes p hp).prime.squarefree
  exact Nat.squarefree_iff_prime_squarefree.mp sq q hq hs

theorem period_from_prime {q d : ℕ} (hq : q.Prime) (_large : 7<q)
    (div : q ∣ 1+3^d) (sq : 49 ∣ 1+q) {t a : ℕ} (ht : Odd t) (S : Finset ℕ) :
    ¬ Hyp (d*t) a S := by
  intro H
  have mem : q ∈ S := H.seed rfl ht hq (by omega) (by omega) div
  apply H.obstruction (d := d) (t := t) (q := 7) (T := {q}) rfl ht
    (by decide) (by decide) (by decide) (Finset.singleton_subset_iff.mpr mem)
  simpa only [Finset.prod_singleton] using dvd_mul_of_dvd_right sq (1+3^d)

/-- For each prime of residue 5 modulo 12, the Euler half-power of 3 equals -1 modulo it. -/
theorem dvd_one_add_three_half_pow {q : ℕ} (hq : q.Prime)
    (h4 : q % 4 = 1) (h3 : q % 3 = 2) : q ∣ 1 + 3 ^ ((q - 1) / 2) := by
  let : Fact q.Prime := ⟨hq⟩
  have two : legendreSym 3 2 = -1 := by
    apply (legendreSym.eq_neg_one_iff 3).2
    rintro ⟨x, hx⟩
    fin_cases x <;> revert hx <;> decide
  have hcast : (q : ℤ) % 3 = 2 := by exact_mod_cast h3
  have chi : legendreSym q 3 = -1 := by
    calc
      legendreSym q 3 = legendreSym 3 q :=
        (legendreSym.quadratic_reciprocity_one_mod_four (q := 3) h4 (by decide)).symm
      _ = legendreSym 3 ((q : ℤ) % 3) := legendreSym.mod 3 q
      _ = -1 := hcast ▸ two
  have euler := legendreSym.eq_pow q (3 : ℤ)
  rw [chi] at euler
  have half : (q - 1) / 2 = q / 2 := by omega
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  rw [half]
  simpa using congrArg (fun z : ZMod q => 1 + z) euler.symm

theorem prime_in_two_classes {m n a b : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hmod : m.Coprime n) (ha : a.Coprime m) (hb : b.Coprime n) (bound : ℕ) :
    ∃ q > bound, q.Prime ∧ q ≡ a [MOD m] ∧ q ≡ b [MOD n] := by
  let x := Nat.chineseRemainder hmod a b
  have hx : x.val.Coprime m := x.property.1.gcd_eq.trans ha
  have hy : x.val.Coprime n := x.property.2.gcd_eq.trans hb
  obtain ⟨q, hgt, hq, hqx⟩ :=
    Nat.forall_exists_prime_gt_and_modEq bound (mul_ne_zero hm hn) (hx.mul_right hy)
  exact ⟨q, hgt, hq, (hqx.of_dvd (dvd_mul_right m n)).trans x.property.1,
    (hqx.of_dvd (dvd_mul_left n m)).trans x.property.2⟩

/-- An excluded base in each even layer, with odd part avoiding any chosen odd M. -/
theorem fresh_base (k M B : ℕ) (hk : 1 ≤ k) (hM : Odd M) :
    ∃ u : ℕ, Odd u ∧ u.Coprime M ∧ B < 2^k*u ∧
      ∀ t : ℕ, Odd t → ∀ a S, ¬ Hyp (2^k*u*t) a S := by
  have posM : 0 < M := by have := Nat.odd_iff.mp hM; omega
  have hb : (147*M-1).Coprime (147*M) := by
    have h := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (147*M-1))
    rwa [show 147*M-1+1=147*M by omega] at h
  have odd : Odd (1 + 2^(k+1)) := ⟨2^k, by rw [pow_succ]; omega⟩
  obtain ⟨q,hB,hq,hp,hs⟩ := prime_in_two_classes
    (pow_ne_zero (k+2) (by decide : (2 : ℕ) ≠ 0)) (by positivity : 147*M ≠ 0)
    (((by decide : Nat.Coprime 2 147).mul_right (Nat.coprime_two_left.mpr hM)).pow_left _)
    ((Nat.coprime_two_right.mpr odd).pow_right _) hb (2*B+9)
  have pos : 0<2^k := by positivity
  have hp' : q%(4*2^k)=1+2*2^k := by
    change q % (2^(k+2)) = (1+2^(k+1)) % (2^(k+2)) at hp
    rw [show 2^(k+2) = 4*2^k by ring, show 2^(k+1)=2*2^k by ring] at hp
    rwa [Nat.mod_eq_of_lt (by omega : 1+2*2^k < 4*2^k)] at hp
  let w := q/(4*2^k)
  have decomp : q=1+2*(2^k*(2*w+1)) := by
    have hi := Nat.mod_add_div q (4*2^k)
    rw [hp'] at hi
    dsimp [w]
    nlinarith only [hi]
  have exponent : (q-1)/2 = 2^k*(2*w+1) := by omega
  have q4 : q%4=1 := by
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
    rw [hj, pow_succ] at decomp
    have ar : q=1+4*(2^j*(2*w+1)) := by nlinarith only [decomp]
    omega
  have hs' := hs.add_right 1
  rw [show 147*M-1+1=147*M by omega] at hs'
  have hd : 147*M ∣ q+1 :=
    Nat.modEq_zero_iff_dvd.mp (hs'.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl))
  have hm : M ∣ q+1 := (dvd_mul_left M 147).trans hd
  have h3 : 3 ∣ q+1 := (dvd_mul_of_dvd_left (by decide : 3 ∣ 147) M).trans hd
  have h49 : 49 ∣ q+1 := (dvd_mul_of_dvd_left (by decide : 49 ∣ 147) M).trans hd
  have hmd : M ∣ 2^k*(2*w+1)+1 := by
    apply (Nat.coprime_two_right.mpr hM).dvd_of_dvd_mul_left
    rwa [show 2*(2^k*(2*w+1)+1)=q+1 by omega]
  have hc : (2^k*(2*w+1)).Coprime M :=
    (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)).coprime_dvd_right hmd
  have div := dvd_one_add_three_half_pow hq q4 (by omega)
  rw [exponent] at div
  refine ⟨2*w+1, ⟨w,rfl⟩, hc.coprime_dvd_left (dvd_mul_left _ _), by omega, ?_⟩
  intro t ht a S
  exact period_from_prime hq (by omega) div (by omega) ht S

/-- Every arithmetic progression through a positive even exponent contains a
whole subprogression of excluded exponents, starting beyond any cutoff B. -/
theorem excluded_subprogression (e N B : ℕ) (he : 0 < e) (heven : Even e) (hN : 0 < N) :
    ∃ E P : ℕ, B < E ∧ e ≤ E ∧ E ≡ e [MOD N] ∧ 0 < P ∧ N ∣ P ∧
      ∀ n : ℕ, ∀ a S, ¬ Hyp (E + P*n) a S := by
  obtain ⟨k,v,hv,hev⟩ := Nat.exists_eq_two_pow_mul_odd he.ne'
  obtain ⟨j,M,hM,hNM⟩ := Nat.exists_eq_two_pow_mul_odd hN.ne'
  have hk : 1 ≤ k := by
    by_contra! low
    simp [show k=0 by omega] at hev
    exact (Nat.not_even_iff_odd.mpr hv) (hev ▸ heven)
  obtain ⟨u,hu,hc,large,exc⟩ := fresh_base k M (B+e) hk hM
  have hu2 := Nat.coprime_two_right.mpr hu
  have hinv : u.Coprime (2*N) := by
    rw [hNM]
    exact hu2.mul_right ((hu2.pow_right j).mul_right hc)
  obtain ⟨t,_,ht⟩ := Nat.exists_mul_mod_eq_of_coprime v hinv (by omega)
  have htv : u*t ≡ v [MOD 2*N] := ht
  have ht2 := htv.of_dvd (dvd_mul_right 2 N)
  have hott : Odd t := by
    change u*t%2 = v%2 at ht2
    rw [Nat.mul_mod, Nat.odd_iff.mp hu, one_mul, Nat.mod_mod, Nat.odd_iff.mp hv] at ht2
    exact Nat.odd_iff.mpr ht2
  have tpos : 0 < t := by have := Nat.odd_iff.mp hott; omega
  let d := 2^k*u
  have big : B+e < d*t := lt_of_lt_of_le large (Nat.le_mul_of_pos_right d tpos)
  have cls : d*t ≡ e [MOD N] := by
    rw [hev]
    simpa only [d, mul_assoc] using (htv.of_dvd (dvd_mul_left N 2)).mul_left (2^k)
  have dpos : 0 < d := by dsimp [d]; omega
  refine ⟨d*t,d*(2*N),by omega,by omega,cls,by positivity,
    dvd_mul_of_dvd_right (dvd_mul_left N 2) d,?_⟩
  intro n a S
  rw [mul_assoc d (2*N) n, ← mul_add]
  apply exc (t+2*N*n) _ a S
  obtain ⟨z,hz⟩ := hott
  exact ⟨z+N*n, by rw [hz]; ring⟩

/-- The body of #219757 H3 after fixing e, with the witness L set to zero. -/
def ZeroBound (e : ℕ) : Prop :=
  ∀ a : ℕ, ∀ S : Finset ℕ,
      5 ≤ a → Odd a →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → ¬ r ^ 2 ∣ 1 + 2 ^ a) →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → ¬ (r ∣ 1 + 2 ^ a ∧ r ∣ 1 + 3 ^ e)) →
      4 ≤ S.card →
      S ⊆ Finset.Icc 3 ((1 + 2 ^ a) * (1 + 3 ^ e)) →
      (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ 3) →
      (S.filter (fun p => p % 3 = 2)).card ≤ e →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → r ∣ 1 + 2 ^ a → r ∈ S) →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → r ∣ 1 + 3 ^ e → r ∈ S) →
      (1 + 2 ^ a) * (1 + 3 ^ e) * (∏ p ∈ S, (1 + p)) =
        2 ^ (a + 1) * 3 ^ e * (∏ p ∈ S, p) →
      (S.filter (fun t => ordCompl[2] (1 + t) = 1)).card ≤ 0

theorem zeroBound_subprogression (e N B : ℕ) (he : 0 < e) (heven : Even e) (hN : 0 < N) :
    ∃ E P : ℕ, B < E ∧ e ≤ E ∧ E ≡ e [MOD N] ∧ 0 < P ∧ N ∣ P ∧
      ∀ n : ℕ, ZeroBound (E + P*n) := by
  obtain ⟨E,P,hB,hs,hc,hp,hn,h⟩ := excluded_subprogression e N B he heven hN
  refine ⟨E,P,hB,hs,hc,hp,hn,?_⟩
  intro n a S _ _ _ _ _ _ primes _ _ core eqn
  exact (h n a S ⟨fun p hp' => (primes p hp').1, core, eqn⟩).elim

/-- A concrete subprogression inside 8 modulo 24. The forced prime is 881
and its successor 882 equals 18 times 49. -/
theorem example_440 (n : ℕ) :
    (440+2640*n) ≡ 8 [MOD 24] ∧ ∀ a S, ¬ Hyp (440+2640*n) a S := by
  refine ⟨by change (440+2640*n)%24 = 8%24; omega, ?_⟩
  have prime : Nat.Prime 881 := by norm_num
  have div := dvd_one_add_three_half_pow prime (by decide) (by decide)
  rw [show (881-1)/2 = (440 : ℕ) by decide] at div
  intro a S
  rw [show 440+2640*n=440*(2*(3*n)+1) by ring]
  exact period_from_prime prime (by decide) div (by decide) ⟨3*n,rfl⟩ S

/-- Keep the earlier exclusions by refining their common progression.
Each induction step eliminates one more consecutive even exponent. -/
theorem repeated_blocks (K e N : ℕ) (he : 0 < e) (heven : Even e)
    (hN : 0 < N) (hNe : Even N) :
    ∃ E P : ℕ, e ≤ E ∧ E ≡ e [MOD N] ∧ 0 < P ∧ N ∣ P ∧
      ∀ n j : ℕ, j < K → ∀ a S, ¬ Hyp (E + P*n + 2*j) a S := by
  induction K with
  | zero =>
    refine ⟨e,N,le_rfl,Nat.ModEq.refl _,hN,dvd_rfl,?_⟩
    intro n j hj
    omega
  | succ K ih =>
    obtain ⟨E,P,hle,hclass,hP,hNP,old⟩ := ih
    obtain ⟨s,hs⟩ := (Nat.modEq_iff_exists_eq_add hle).mp hclass.symm
    have parity : Even (E+2*K) := by
      rw [hs]
      exact (heven.add (hNe.mul_right s)).add (even_two.mul_right K)
    obtain ⟨F,Q,_,hle',hc,hQ,hPQ,last⟩ :=
      excluded_subprogression (E+2*K) P 0 (by omega) parity hP
    obtain ⟨t,ht⟩ := (Nat.modEq_iff_exists_eq_add hle').mp hc.symm
    have hnew : E+P*t ≡ e [MOD N] := by
      have aux : P*t ≡ 0 [MOD N] := (dvd_mul_of_dvd_left hNP t).modEq_zero_nat
      simpa only [add_zero] using hclass.add aux
    refine ⟨E+P*t,Q,by omega,hnew,hQ,hNP.trans hPQ,?_⟩
    intro n j hj a S
    by_cases eq : j = K
    · rw [eq, show E+P*t+Q*n+2*K = F+Q*n by omega]
      exact last n a S
    · obtain ⟨r,hr⟩ := hPQ
      rw [show E+P*t+Q*n+2*j = E+P*(t+r*n)+2*j by rw [hr]; ring]
      exact old (t+r*n) j (by omega) a S

/-- For any length and cutoff, a block of consecutive even exponents past
the cutoff is ruled out, and that same pattern repeats periodically. -/
theorem zeroBound_blocks (K B : ℕ) :
    ∃ E P : ℕ, B < E ∧ Even E ∧ 0 < P ∧ Even P ∧
      ∀ n j : ℕ, j < K → ZeroBound (E+P*n+2*j) := by
  obtain ⟨E,P,hle,cls,hP,heP,h⟩ :=
    repeated_blocks K (2*(B+1)) 2 (by omega) (even_two.mul_right _) (by decide) even_two
  obtain ⟨s,hs⟩ := (Nat.modEq_iff_exists_eq_add hle).mp cls.symm
  have hE : Even E := by rw [hs]; exact (even_two.mul_right _).add (even_two.mul_right _)
  refine ⟨E,P,by omega,hE,hP,even_iff_two_dvd.mpr heP,?_⟩
  intro n j hj a S _ _ _ _ _ _ primes _ _ core eqn
  exact (h n j hj a S ⟨fun p hp' => (primes p hp').1, core, eqn⟩).elim

/-- Three consecutive even exponents, using the odd multipliers 7, 5 and 3. -/
theorem explicit_triple :
    (∀ a S, ¬ Hyp 15428 a S) ∧ (∀ a S, ¬ Hyp 15430 a S) ∧ (∀ a S, ¬ Hyp 15432 a S) := by
  have cert (q t : ℕ) (hq : q.Prime) (hl : 7 < q) (h4 : q%4=1)
      (h3 : q%3=2) (hs : 49 ∣ 1+q) (ht : Odd t) :
      ∀ a S, ¬ Hyp ((q-1)/2*t) a S :=
    fun _ S => period_from_prime hq hl (dvd_one_add_three_half_pow hq h4 h3) hs ht S
  refine ⟨?_, ?_, ?_⟩
  · exact cert 4409 7 (by norm_num) (by decide) (by decide) (by decide) (by decide) ⟨3,rfl⟩
  · exact cert 6173 5 (by norm_num) (by decide) (by decide) (by decide) (by decide) ⟨2,rfl⟩
  · exact cert 10289 3 (by norm_num) (by decide) (by decide) (by decide) (by decide) ⟨1,rfl⟩

#print axioms explicit_triple
#print axioms repeated_blocks
#print axioms zeroBound_blocks
#print axioms example_440
#print axioms fresh_base
#print axioms excluded_subprogression
#print axioms zeroBound_subprogression
end UnitaryCore
