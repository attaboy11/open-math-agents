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

/-!
# Two seed obstructions and a resource bound for the ternary core of Erdős 1052
Following AaronChapman's H3 of #219757. See FreshExclusions for the prime
support identity and credits. These observations concern necessary conditions.
-/

namespace UnitaryCore
open Finset

/-- The two support rules and primality from the fixed-exponent H3 statement. -/
structure Tree (e a : ℕ) (S : Finset ℕ) : Prop extends Hyp e a S where
  binary : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 3 → p ∣ 1+2^a → p ∈ S

theorem Hyp.unique {e a : ℕ} {S : Finset ℕ} (H : Hyp e a S)
    {p q r : ℕ} (hp : p ∈ S) (hq : q ∈ S) (hr : r.Prime)
    (h2 : (r*r).Coprime 2) (h3 : (r*r).Coprime 3)
    (dp : r ∣ 1+p) (dq : r ∣ 1+q) : p=q := by
  by_contra ne
  have sub : ({p,q} : Finset ℕ) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  apply H.obstruction (d := e) (t := 1) (q := r) (by simp) (by decide) hr h2 h3 sub
  rw [Finset.prod_insert (by simpa using ne : p ∉ ({q} : Finset ℕ)), Finset.prod_singleton]
  exact dvd_mul_of_dvd_right (Nat.mul_dvd_mul dp dq) _

theorem seed_iff_progression {p b n d : ℕ}
    (ord : orderOf (b : ZMod p) = 2*d)
    (hd : 0 < d) (base : p ∣ 1+b^d) :
    p ∣ 1+b^n ↔ n ≡ d [MOD 2*d] := by
  have fin : IsOfFinOrder (b : ZMod p) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨2*d, by omega, ord ▸ pow_orderOf_eq_one _⟩
  have eq := (ZMod.natCast_eq_zero_iff _ _).mpr base
  push_cast at eq
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [← ord, ← fin.pow_eq_pow_iff_modEq]
  exact ⟨fun h => add_left_cancel (h.trans eq.symm), fun h => h ▸ eq⟩

theorem base_two_1777 (a : ℕ) : 1777 ∣ 1+2^a ↔ a ≡ 37 [MOD 74] := by
  apply seed_iff_progression (d := 37) _ (by decide) (by decide)
  change orderOf (2 : ZMod 1777) = 74
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) (by decide) ?_
  intro p hp hd
  rw [show 74=2*37 by decide] at hd
  have aux : p = 2 ∨ p = 37 := (hp.dvd_mul.mp hd).imp
    (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)).mp
    (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 37)).mp
  rcases aux with rfl|rfl <;> decide

lemma pow_mod_1777 (k : ℕ) :
    (3 : ZMod 1777)^k = 1 ↔ (3:ℕ)^k % 1777 = 1 := by
  simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, Nat.mod_eq_of_lt (by decide : 1 < 1777)]
    using ZMod.natCast_eq_natCast_iff' (3^k) 1 1777

set_option exponentiation.threshold 1024 in
theorem base_three_1777 (e : ℕ) : 1777 ∣ 1+3^e ↔ e ≡ 444 [MOD 888] := by
  apply seed_iff_progression (d := 444) _ (by decide) (by decide)
  change orderOf (3 : ZMod 1777) = 888
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ((pow_mod_1777 _).mpr (by decide)) ?_
  intro p hp hd
  rw [show 888=2^3*(3*37) by decide] at hd
  have aux : p = 2 ∨ p = 3 ∨ p = 37 := by
    rcases hp.dvd_mul.mp hd with h | h
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)).mp (hp.dvd_of_dvd_pow h))
    · exact Or.inr ((hp.dvd_mul.mp h).imp
        (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).mp
        (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 37)).mp)
  rcases aux with rfl|rfl|rfl <;> rw [ne_eq,pow_mod_1777] <;> decide

theorem seed_multiple {p b d t : ℕ} (div : p ∣ 1+b^d) (ht : Odd t) :
    p ∣ 1+b^(d*t) := by
  apply div.trans
  simpa only [one_pow, ← pow_mul] using ht.nat_add_dvd_pow_add_pow 1 (b^d)

theorem large_prime : Nat.Prime 25781083 := by norm_num

theorem Tree.binary_exclusion {e a : ℕ} {S : Finset ℕ} (H : Tree e a S) :
    ¬ a ≡ 37 [MOD 74] := by
  intro ha
  have h1 : 1777 ∈ S := H.binary _ (by norm_num) (by decide) (by decide)
    ((base_two_1777 a).mpr ha)
  change a%74 = 37%74 at ha
  have h2 : 25781083 ∈ S := by
    apply H.binary _ large_prime (by decide) (by decide)
    rw [show a=37*(2*(a/74)+1) by omega]
    have ht : Odd (2*(a/74)+1) := ⟨_,rfl⟩
    exact seed_multiple (p := 25781083) (b := 2) (d := 37) (by decide) ht
  exact (by decide : 1777 ≠ 25781083)
    (H.toHyp.unique h1 h2 (by decide : Nat.Prime 7) (by decide) (by decide) (by decide) (by decide))

theorem Hyp.ternary_exclusion {e a : ℕ} {S : Finset ℕ} (H : Hyp e a S) :
    ¬ e ≡ 444 [MOD 888] := by
  intro he
  have h1 : 1777 ∈ S := H.core _ (by norm_num) (by decide) (by decide)
    ((base_three_1777 e).mpr he)
  change e%888 = 444%888 at he
  have h2 : 6481 ∈ S := H.seed (d := 12) (t := 2*(37*(e/888)+18)+1)
    (by omega) ⟨_,rfl⟩ (by norm_num) (by decide) (by decide) (by decide)
  exact (by decide : 1777 ≠ 6481)
    (H.unique h1 h2 (by decide : Nat.Prime 7) (by decide) (by decide) (by decide) (by decide))

theorem Tree.no_direct_1777 {e a : ℕ} {S : Finset ℕ} (H : Tree e a S) :
    ¬ 1777 ∣ (1+2^a)*(1+3^e) := by
  rw [(by norm_num : Nat.Prime 1777).dvd_mul, base_two_1777, base_three_1777]
  exact not_or_intro H.binary_exclusion H.toHyp.ternary_exclusion

#print axioms Tree.no_direct_1777
end UnitaryCore

/-!
# Charging binary roots to factors of 3

We use only assumptions already present in H3 of #219757. A binary root
is a prime in S dividing 1 + 2^a. A vertex counted by bad supplies a factor
of 3 through its successor. Distinct binary roots cannot share such a charge.
-/
namespace UnitaryCore
open Finset

structure Forest (e a : ℕ) (S : Finset ℕ) : Prop extends Tree e a S where
  large : ∀ p ∈ S, 3 < p

def bad (S : Finset ℕ) := S.filter (fun p => p % 3 = 2)
def roots (a : ℕ) (S : Finset ℕ) :=
  S.filter (fun p => p ∣ 1+2^a ∧ (p%4 = 3 ∨ p%3 = 2))

lemma three_seed_val {a : ℕ} (ha : Odd a) :
    padicValNat 3 (1+2^a) = 1+padicValNat 3 a := by
  have hh := padicValNat.pow_add_pow (p := 3) (x := 1) (y := 2)
    (by decide) (by decide) (by decide) ha
  rw [one_pow, show 1+2=(3:ℕ) by decide, padicValNat.self (by decide : 1 < 3)] at hh
  exact hh

theorem Forest.budget {e a : ℕ} {S : Finset ℕ} (H : Forest e a S) (ha : Odd a) :
    1 + padicValNat 3 a + (bad S).card ≤ e := by
  have bin : 3^(1 + padicValNat 3 a) ∣ 1+2^a := by
    rw [← three_seed_val ha]
    exact pow_padicValNat_dvd
  have dp : 3^(bad S).card ∣ ∏ q ∈ S, (1+q) := by
    have ht : bad S ⊆ S := Finset.filter_subset _ _
    apply dvd_trans _ (Finset.prod_dvd_prod_of_subset _ _ (fun q : ℕ => 1+q) ht)
    rw [← Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    intro q hq
    have := (Finset.mem_filter.mp hq).2
    omega
  let k := 1+padicValNat 3 a + (bad S).card
  have dvd : 3^k ∣ 2^(a+1)*3^e*(∏ p ∈ S, p) := by
    rw [← H.eqn, show k = 1+padicValNat 3 a + (bad S).card from rfl, pow_add]
    exact Nat.mul_dvd_mul (dvd_mul_of_dvd_left bin _) dp
  have c : Nat.Coprime 3 (∏ p ∈ S, p) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro p hp
    exact (Nat.coprime_primes (by decide : Nat.Prime 3) (H.primes p hp)).mpr
      (ne_of_lt (H.large p hp))
  have dd := (c.pow_left k).dvd_of_dvd_mul_right dvd
  have d3 : 3^k ∣ 3^e :=
    (((by decide : Nat.Coprime 3 2).pow_right (a+1)).pow_left k).dvd_of_dvd_mul_left dd
  exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < (3:ℕ))).mp d3

lemma nontrivial_factor {m n : ℕ} (hm : 1 < m) (hn : n % m ≠ 1) (pos : 0 < n) :
    ∃ r, r.Prime ∧ r ∣ n ∧ r % m ≠ 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have ne : n ≠ 1 := by
      rintro rfl
      exact hn (Nat.mod_eq_of_lt hm)
    obtain ⟨r,hr,div⟩ := Nat.exists_prime_and_dvd ne
    by_cases h : r%m = 1
    · obtain ⟨b,rfl⟩ := div
      have bp : 0 < b := Nat.pos_of_mul_pos_left pos
      have less : b < r*b := by simpa using Nat.mul_lt_mul_of_pos_right hr.one_lt bp
      have hb : b % m ≠ 1 := by
        intro eq
        apply hn
        rw [Nat.mul_mod, h, eq, one_mul, Nat.mod_eq_of_lt hm]
      obtain ⟨q,hq,dq,nq⟩ := ih b less hb bp
      exact ⟨q,hq,dvd_mul_of_dvd_right dq r,nq⟩
    · exact ⟨r,hr,div,h⟩

lemma bad_factor {n : ℕ} (ho : Odd n) (h : n % 3 = 2) :
    ∃ r, r.Prime ∧ r ∣ n ∧ 3 < r ∧ r % 3 = 2 := by
  obtain ⟨r,hr,d,nr⟩ := nontrivial_factor (m := 3) (n := n) (by decide) (by omega) ho.pos
  have odd := Nat.odd_iff.mp (ho.of_dvd_nat d)
  have nd : ¬3 ∣ r := fun dr => (by omega : ¬3 ∣ n) (dr.trans d)
  have := hr.two_le
  exact ⟨r,hr,d,by omega,by omega⟩

lemma binary_residue {q a : ℕ} (hq : q.Prime) (h4 : q%4 = 3)
    (div : q ∣ 1+2^a) : q%8 = 3 := by
  by_contra not3
  have h7 : q%8 = 7 := by omega
  let : Fact q.Prime := ⟨hq⟩
  have chi : legendreSym q 2 = 1 := by
    rw [legendreSym.at_two (by omega), ZMod.χ₈_nat_eq_if_mod_eight]
    simp [h7, show q%2 ≠ 0 by omega]
  have hh := legendreSym.eq_pow q (2 : ℤ)
  rw [chi] at hh
  have hpow : (2 : ZMod q)^(q/2) = 1 := by simpa using hh.symm
  have hd := (ZMod.natCast_eq_zero_iff _ _).mpr div
  push_cast at hd
  have neg : (2 : ZMod q)^a = -1 := eq_neg_of_add_eq_zero_right hd
  have ht : Odd (q/2) := ⟨q/4, by omega⟩
  have contra : (-1 : ZMod q) = 1 := by
    calc
      (-1 : ZMod q) = (-1 : ZMod q)^(q/2) := ht.neg_one_pow.symm
      _ = 1 := by rw [← neg, ← pow_mul, mul_comm, pow_mul, hpow, one_pow]
  have two : (2 : ZMod q) = 0 := by rw [show (2 : ZMod q) = 1+1 by norm_num, ← neg_eq_iff_add_eq_zero, contra]
  have dv : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using two)
  have := Nat.le_of_dvd (by decide : 0 < 2) dv
  omega

theorem Hyp.successor {e a p q : ℕ} {S : Finset ℕ} (H : Hyp e a S)
    (hp : p ∈ S) (hq : q.Prime) (h2 : q.Coprime 2) (h3 : q.Coprime 3)
    (div : q ∣ 1+p) : q ∈ S := by
  have hp' := div.trans (Finset.dvd_prod_of_mem (fun n : ℕ => 1+n) hp)
  have hr : q ∣ 2^(a+1)*3^e*(∏ u ∈ S, u) := H.eqn ▸ dvd_mul_of_dvd_right hp' _
  have hs := ((h2.pow_right (a+1)).mul_right (h3.pow_right e)).dvd_of_dvd_mul_left hr
  obtain ⟨x,hx,hqx⟩ := (hq.prime.dvd_finsetProd_iff (fun n : ℕ => n)).mp hs
  exact (Nat.prime_dvd_prime_iff_eq hq (H.primes x hx)).mp hqx ▸ hx


#print axioms Forest.budget
#print axioms binary_residue
end UnitaryCore

namespace UnitaryCore
open Finset

/-- Prime seed factors which either pay a factor of 3 immediately or
have a child that does. -/
def charged (e a : ℕ) (S : Finset ℕ) :=
  S.filter (fun p => p ∣ (1+2^a)*(1+3^e) ∧ (p%3 = 2 ∨ (p ∣ 1+2^a ∧ p%4 = 3)))

theorem Forest.seed_separate {e a p q : ℕ} {S : Finset ℕ} (H : Forest e a S)
    (hp : p ∈ S) (hq : q ∈ S) (dp : p ∣ (1+2^a)*(1+3^e)) :
    ¬ p ∣ 1+q := by
  intro dq
  have pp := H.primes p hp
  have lp := H.large p hp
  have d : p*p ∣ 2^(a+1)*3^e*(∏ r ∈ S, r) := by
    rw [← H.eqn]
    exact Nat.mul_dvd_mul dp (dq.trans (Finset.dvd_prod_of_mem (fun n : ℕ => 1+n) hq))
  have h2 : p.Coprime 2 := (Nat.coprime_primes pp (by decide)).mpr (by omega)
  have h3 : p.Coprime 3 := (Nat.coprime_primes pp (by decide)).mpr (by omega)
  have h := (h2.pow_right (a+1)).mul_right (h3.pow_right e)
  have ds := (h.mul_left h).dvd_of_dvd_mul_left d
  have sq : Squarefree (∏ r ∈ S, r) := by
    apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro x hx y hy ne
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (H.primes _ hx) (H.primes _ hy)).mpr ne)
    · exact fun x hx => (H.primes x hx).prime.squarefree
  exact Nat.squarefree_iff_prime_squarefree.mp sq p pp ds

lemma Forest.charge {e a p : ℕ} {S : Finset ℕ} (H : Forest e a S)
    (h : p ∈ charged e a S) :
    ∃ r ∈ bad S, r = p ∨ r ∣ 1+p := by
  obtain ⟨hp,_,hpay⟩ := Finset.mem_filter.mp h
  by_cases h3 : p%3 = 2
  · exact ⟨p, Finset.mem_filter.mpr ⟨hp,h3⟩, Or.inl rfl⟩
  obtain ⟨d,hm⟩ := hpay.resolve_left h3
  have prime := H.primes p hp
  have lp := H.large p hp
  have nd : ¬ 3 ∣ p := fun dv =>
    (by omega : (3:ℕ) ≠ p) ((Nat.prime_dvd_prime_iff_eq (by decide) prime).mp dv)
  have h8 := binary_residue prime hm d
  obtain ⟨r,hr,dr,lr,rr⟩ := bad_factor (n := (1+p)/4)
    (Nat.odd_iff.mpr (by omega)) (by omega)
  have div : r ∣ 1+p := dr.trans ⟨4,by omega⟩
  have mem := H.toHyp.successor hp hr
    ((Nat.coprime_primes hr (by decide : Nat.Prime 2)).mpr (by omega))
    ((Nat.coprime_primes hr (by decide : Nat.Prime 3)).mpr (by omega)) div
  exact ⟨r,Finset.mem_filter.mpr ⟨mem,rr⟩,Or.inr div⟩

lemma Forest.same_charge {e a p q r : ℕ} {S : Finset ℕ} (H : Forest e a S)
    (hp : p ∈ charged e a S) (hq : q ∈ charged e a S) (hr : r ∈ bad S)
    (dp : r = p ∨ r ∣ 1+p) (dq : r = q ∨ r ∣ 1+q) : p=q := by
  obtain ⟨mp,sp,_⟩ := Finset.mem_filter.mp hp
  obtain ⟨mq,sq,_⟩ := Finset.mem_filter.mp hq
  have mr := (Finset.mem_filter.mp hr).1
  have pr := H.primes r mr
  have lr := H.large r mr
  rcases dp with eq|d <;> rcases dq with eq'|d'
  · exact eq.symm.trans eq'
  · exact (H.seed_separate mp mq sp (eq ▸ d')).elim
  · exact (H.seed_separate mq mp sq (eq' ▸ d)).elim
  · have h2 : r.Coprime 2 := (Nat.coprime_primes pr (by decide)).mpr (by omega)
    have h3 : r.Coprime 3 := (Nat.coprime_primes pr (by decide)).mpr (by omega)
    exact H.toHyp.unique mp mq pr (h2.mul_left h2) (h3.mul_left h3) d d'

theorem Forest.charged_le {e a : ℕ} {S : Finset ℕ} (H : Forest e a S) :
    (charged e a S).card ≤ (bad S).card := by
  classical
  have ex : ∀ p : ↥(charged e a S), ∃ r : ↥(bad S), r.val = p.val ∨ r.val ∣ 1+p.val := by
    intro p
    obtain ⟨r,hr,d⟩ := H.charge p.property
    exact ⟨⟨r,hr⟩,d⟩
  choose f hf using ex
  apply Finset.card_le_card_of_injective (f := f)
  intro p q eq
  have hp := hf p
  rw [eq] at hp
  exact Subtype.ext (H.same_charge p.property q.property (f q).property hp (hf q))

/-- A prime congruent to 2 modulo 3 is always contributed by the ternary seed. -/
lemma Forest.ternary_cost {e a : ℕ} {S : Finset ℕ} (H : Forest e a S)
    (he : 0 < e) (ev : Even e) :
    ∃ p ∈ charged e a S, ¬ p ∈ roots a S := by
  have h3 : 3 ∣ 3^e := dvd_pow_self 3 he.ne'
  have h4 : 3^e % 4 = 1 := by
    obtain ⟨k,hk⟩ := ev
    have h : (3:ℕ)^2 ≡ 1 [MOD 4] := by decide
    have h' := h.pow k
    rw [← pow_mul, two_mul, ← hk, one_pow] at h'
    exact h'
  obtain ⟨p,pp,d,lp,res⟩ := bad_factor (n := (1+3^e)/2)
    (Nat.odd_iff.mpr (by omega)) (by omega)
  have div : p ∣ 1+3^e := d.trans ⟨2,by omega⟩
  have hp := H.core p pp (by omega) (by omega) div
  refine ⟨p, Finset.mem_filter.mpr ⟨hp, dvd_mul_of_dvd_right div _, Or.inl res⟩, ?_⟩
  intro mem
  have d2 := (Finset.mem_filter.mp mem).2.1
  have c2 : p.Coprime 2 := (Nat.coprime_primes pp (by decide)).mpr (by omega)
  have c3 : p.Coprime 3 := (Nat.coprime_primes pp (by decide)).mpr (by omega)
  have double : p*p ∣ 2^(a+1)*3^e*(∏ r ∈ S, r) := by
    rw [← H.eqn]
    exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul d2 div) _
  have c := (c2.pow_right (a+1)).mul_right (c3.pow_right e)
  have ds := (c.mul_left c).dvd_of_dvd_mul_left double
  have sq : Squarefree (∏ r ∈ S, r) := by
    apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro x hx y hy ne
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (H.primes _ hx) (H.primes _ hy)).mpr ne)
    · exact fun x hx => (H.primes x hx).prime.squarefree
  exact Nat.squarefree_iff_prime_squarefree.mp sq p pp ds

theorem Forest.root_bound {e a : ℕ} {S : Finset ℕ} (H : Forest e a S)
    (he : 0 < e) (ev : Even e) (ha : Odd a) :
    (roots a S).card + padicValNat 3 a + 2 ≤ e := by
  have sub : roots a S ⊆ charged e a S := by
    intro p hp
    obtain ⟨mem,d,h⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨mem,dvd_mul_of_dvd_left d _,h.symm.imp_right (fun r => ⟨d,r⟩)⟩
  obtain ⟨p,hp,np⟩ := H.ternary_cost he ev
  have lt := Finset.card_lt_card (show roots a S ⊂ charged e a S from ⟨sub,fun rev => np (rev hp)⟩)
  have := H.charged_le
  have := H.budget ha
  omega

#print axioms Forest.root_bound
end UnitaryCore

/-! Odd divisor layers of the binary seed. We count primes 3 mod 4 by
multiplying their signs. The exponent index is the order of -2. -/
namespace UnitaryCore
open Finset

def cofactor (d : ℕ) := ordCompl[3] (1+2^d)
def signedPrimes (d : ℕ) := (cofactor d).primeFactors.filter (fun p => p%4=3)
noncomputable def idx (p : ℕ) := orderOf (-(2 : ZMod p))

lemma order_test {d : ℕ} (hd : Odd d) (p : ℕ) :
    idx p ∣ d ↔ p ∣ 1+2^d := by
  rw [idx,orderOf_dvd_iff_pow_eq_one,hd.neg_pow,← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [neg_eq_iff_add_eq_zero,add_comm]

lemma cofactor_div (d : ℕ) : cofactor d ∣ 1+2^d := Nat.ordCompl_dvd _ _

lemma cofactor_eq (d : ℕ) (hd : Odd d) :
    3^(1+padicValNat 3 d)*cofactor d = 1+2^d := by
  rw [← three_seed_val hd, ← Nat.factorization_def _ (by decide : Nat.Prime 3)]
  exact Nat.ordProj_mul_ordCompl_eq_self _ _

lemma cofactor_odd {d : ℕ} (hd : Odd d) : Odd (cofactor d) := by
  have d2 : 2 ∣ 2^d := dvd_pow_self 2 hd.pos.ne'
  exact Odd.of_dvd_nat (Nat.odd_iff.mpr (by omega : (1+2^d)%2=1)) (cofactor_div d)

lemma mem_cofactor {p d : ℕ} (hd : Odd d) :
    p ∈ (cofactor d).primeFactors ↔ p.Prime ∧ 3 < p ∧ idx p ∣ d := by
  rw [Nat.mem_primeFactors, order_test hd]
  constructor
  · rintro ⟨hp,hp',_⟩
    have h1 := Nat.odd_iff.mp ((cofactor_odd hd).of_dvd_nat hp')
    have h2 : ¬ 3 ∣ cofactor d := Nat.not_dvd_ordCompl (n := 1+2^d) (by decide : Nat.Prime 3) (by positivity)
    have h3 := hp.two_le
    refine ⟨hp,?_,hp'.trans (cofactor_div d)⟩
    by_contra! low
    obtain rfl : p=3 := by omega
    contradiction
  · rintro ⟨hp,lp,dv⟩
    rw [← cofactor_eq d hd] at dv
    have cop : p.Coprime 3 := (Nat.coprime_primes hp (by decide)).mpr (by omega)
    exact ⟨hp,(cop.pow_right _).dvd_of_dvd_mul_left dv,(cofactor_odd hd).pos.ne'⟩

lemma signed_sub {d a : ℕ} (ha : Odd a) (da : d ∣ a) :
    signedPrimes d = (signedPrimes a).filter (fun p => idx p ∣ d) := by
  ext p
  simp only [signedPrimes,mem_filter,mem_cofactor ha,mem_cofactor (ha.of_dvd_nat da)]
  exact ⟨fun h => ⟨⟨⟨h.1.1,h.1.2.1,h.1.2.2.trans da⟩,h.2⟩,h.1.2.2⟩,
    fun h => ⟨⟨h.1.1.1,h.1.1.2.1,h.2⟩,h.1.2⟩⟩

theorem Forest.signed_subset {e a : ℕ} {S : Finset ℕ} (H : Forest e a S)
    (ha : Odd a) : signedPrimes a ⊆ roots a S := by
  intro p h
  obtain ⟨hp,hm⟩ := Finset.mem_filter.mp h
  obtain ⟨pr,lp,ix⟩ := (mem_cofactor ha).mp hp
  have d := (order_test ha p).mp ix
  exact Finset.mem_filter.mpr ⟨H.binary p pr (by omega) (by omega) d,d,Or.inl hm⟩

lemma cofactor_sq {a d : ℕ} (ha : Odd a) (da : d ∣ a)
    (clean : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → ¬r^2 ∣ 1+2^a) :
    Squarefree (cofactor d) := by
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro p pr hs
  have hd := ha.of_dvd_nat da
  have mem : p ∈ (cofactor d).primeFactors := Nat.mem_primeFactors.mpr
    ⟨pr,(dvd_mul_right p p).trans hs,(cofactor_odd hd).pos.ne'⟩
  have lp := ((mem_cofactor hd).mp mem).2.1
  apply clean p pr (by omega) (by omega)
  obtain ⟨k,hk⟩ := da
  have ho := ha.of_dvd_nat (show k ∣ a by rw [hk]; exact dvd_mul_left _ _)
  rw [hk,pow_two]
  exact seed_multiple (d := d) (b := 2) (hs.trans (cofactor_div d)) ho

lemma prod_sign (s : Finset ℕ) (h : ∀ p ∈ s, Odd p) :
    (∏ p ∈ s, p)%4 = 1+2*((s.filter (fun p => p%4=3)).card%2) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have odd := Nat.odd_iff.mp (h x (by simp))
    have hs := ih (fun p hp => h p (by simp [hp]))
    rw [Finset.prod_insert hx,Nat.mul_mod,hs,Finset.filter_insert]
    split_ifs with hh
    · rw [Finset.card_insert_of_notMem (by simp [hx]),hh]
      omega
    · rw [show x%4=1 by omega, one_mul]
      omega

lemma parity_formula {a d : ℕ} (ha : Odd a) (da : d ∣ a)
    (clean : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → ¬r^2 ∣ 1+2^a)
    (sq : Squarefree d) (hd : 1 < d) :
    (signedPrimes d).card%2 = if 3 ∣ d then 0 else 1 := by
  have od := ha.of_dvd_nat da
  have sign := prod_sign (cofactor d).primeFactors
    (fun p hp => (cofactor_odd od).of_dvd_nat (Nat.dvd_of_mem_primeFactors hp))
  rw [Nat.prod_primeFactors_of_squarefree (cofactor_sq ha da clean)] at sign
  change cofactor d % 4 = 1 + 2*((signedPrimes d).card%2) at sign
  have div : 4 ∣ 2^d := by
    change 2^2 ∣ 2^d
    exact pow_dvd_pow 2 hd
  have eq := cofactor_eq d od
  split_ifs with h
  · have val : padicValNat 3 d = 1 := by
      rw [← Nat.factorization_def _ (by decide : Nat.Prime 3)]
      exact Nat.factorization_eq_one_of_squarefree sq (by decide) h
    rw [val,show (3:ℕ)^(1+1)=9 by decide] at eq
    omega
  · rw [padicValNat.eq_zero_of_not_dvd h,show (3:ℕ)^(1+0)=3 by decide] at eq
    omega

#print axioms parity_formula
end UnitaryCore

/-!
# Parity inversion for the orders of -2

For d squarefree, place one formal count at 1 and at 3. For every d,
the count over its divisors now has the parity of the number of those
divisors. Removing the proper divisors shows that each exact order has
odd adjusted count. There are 2^ω(a) such orders including the formal ones.
-/
namespace UnitaryCore
open Finset

noncomputable def layer (a k : ℕ) :=
  ((signedPrimes a).filter (fun p => idx p = k)).card

noncomputable def adjusted (a k : ℕ) :=
  layer a k + (if k=1 then 1 else 0) + (if k=3 then 1 else 0)

lemma sum_layer {a d : ℕ} (ha : Odd a) (da : d ∣ a) :
    ∑ k ∈ d.divisors, layer a k = (signedPrimes d).card := by
  have dn := (ha.of_dvd_nat da).pos.ne'
  have images : Set.MapsTo idx ↑(signedPrimes d) ↑d.divisors := by
    intro p hp
    rw [signed_sub ha da] at hp
    exact Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hp).2,dn⟩
  rw [Finset.card_eq_sum_card_fiberwise images]
  apply Finset.sum_congr rfl
  intro k hk
  have kd := Nat.dvd_of_mem_divisors hk
  unfold layer
  rw [signed_sub ha da]
  congr 1
  ext p
  simp only [Finset.mem_filter]
  exact ⟨fun h => ⟨⟨h.1,h.2.symm ▸ kd⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩

lemma sum_adjusted {a d : ℕ} (ha : Odd a) (da : d ∣ a) :
    ∑ k ∈ d.divisors, adjusted a k =
      (signedPrimes d).card + 1 + (if 3 ∣ d then 1 else 0) := by
  have dn := (ha.of_dvd_nat da).pos.ne'
  simp only [adjusted,Finset.sum_add_distrib,sum_layer ha da]
  simp [Finset.sum_ite_eq', Nat.mem_divisors,dn]

lemma num_divisors {d : ℕ} (sq : Squarefree d) :
    d.divisors.card = 2^d.primeFactors.card := by
  rw [Nat.card_divisors sq.ne_zero, ← Finset.prod_const]
  apply Finset.prod_congr rfl
  intro p hp
  rw [Nat.factorization_eq_one_of_squarefree sq (Nat.prime_of_mem_primeFactors hp)
    (Nat.dvd_of_mem_primeFactors hp)]

lemma total_parity {a d : ℕ} (ha : Odd a) (da : d ∣ a)
    (clean : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → ¬r^2 ∣ 1+2^a)
    (sq : Squarefree d) :
    (∑ k ∈ d.divisors, adjusted a k) ≡ (∑ _k ∈ d.divisors, 1) [MOD 2] := by
  rw [sum_adjusted ha da]
  simp only [Finset.sum_const, smul_eq_mul,mul_one]
  by_cases h1 : d=1
  · subst d
    have h : cofactor 1 = 1 := by
      have eq := cofactor_eq 1 (by decide)
      rw [padicValNat.eq_zero_of_not_dvd (by decide : ¬3 ∣ (1 : ℕ))] at eq
      norm_num at eq
      omega
    simp [signedPrimes,h,Nat.ModEq]
  · have hd := sq.ne_zero
    have h := parity_formula ha da clean sq (by omega)
    have even : 2 ∣ d.divisors.card := by
      rw [num_divisors sq]
      obtain ⟨p,hp,dv⟩ := Nat.exists_prime_and_dvd h1
      exact dvd_pow_self _ (Finset.card_pos.mpr
        ⟨p,Nat.mem_primeFactors.mpr ⟨hp,dv,hd⟩⟩).ne'
    unfold Nat.ModEq
    split_ifs at * <;> omega

theorem layer_parity {a d : ℕ} (ha : Odd a)
    (clean : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → ¬r^2 ∣ 1+2^a)
    (da : d ∣ a) (sq : Squarefree d) : adjusted a d ≡ 1 [MOD 2] := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    have mem := Nat.mem_divisors_self d sq.ne_zero
    have diff : (∑ k ∈ d.divisors.erase d, adjusted a k) ≡
        (∑ _k ∈ d.divisors.erase d, 1) [MOD 2] := by
      apply Nat.ModEq.sum
      intro k hk
      obtain ⟨ne,hm⟩ := Finset.mem_erase.mp hk
      have kd := Nat.dvd_of_mem_divisors hm
      exact ih k (lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero sq.ne_zero) kd) ne)
        (kd.trans da) (sq.squarefree_of_dvd kd)
    apply Nat.ModEq.add_right_cancel diff
    rw [Finset.add_sum_erase _ _ mem, Finset.add_sum_erase _ (fun _ : ℕ => (1:ℕ)) mem]
    exact total_parity ha da clean sq

theorem exact_order_witness {a d : ℕ} (ha : Odd a)
    (clean : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → ¬r^2 ∣ 1+2^a)
    (da : d ∣ a) (sq : Squarefree d) (d1 : d ≠ 1) (d3 : d ≠ 3) :
    ∃ p : ℕ, p.Prime ∧ 3 < p ∧ p ∣ 1+2^a ∧ p%4=3 ∧ idx p=d := by
  have h := layer_parity ha clean da sq
  simp only [adjusted,if_neg d1,if_neg d3,add_zero,Nat.ModEq] at h
  have hp : 0 < layer a d := by omega
  obtain ⟨p,hp⟩ := Finset.card_pos.mp hp
  obtain ⟨mem,eq⟩ := Finset.mem_filter.mp hp
  obtain ⟨prime,hm⟩ := Finset.mem_filter.mp mem
  obtain ⟨hq,lp,dv⟩ := (mem_cofactor ha).mp prime
  exact ⟨p,hq,lp,(order_test ha p).mp dv,hm,eq⟩

theorem Forest.exponential_bound {e a : ℕ} {S : Finset ℕ} (H : Forest e a S)
    (he : 0 < e) (ev : Even e) (ha : Odd a)
    (clean : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → ¬r^2 ∣ 1+2^a) :
    2^a.primeFactors.card + 1 ≤ e := by
  let D := ∏ p ∈ a.primeFactors, p
  have sq : Squarefree D := by
    apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro x hx y hy ne
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes
        (Nat.prime_of_mem_primeFactors hx) (Nat.prime_of_mem_primeFactors hy)).mpr ne)
    · intro p hp
      exact (Nat.prime_of_mem_primeFactors hp).prime.squarefree
  have da : D ∣ a := Nat.prod_primeFactors_dvd a
  have sz : 2^a.primeFactors.card ≤ ∑ k ∈ D.divisors, adjusted a k := by
    rw [← Nat.primeFactors_prod_primeFactors a, ← num_divisors sq]
    calc
      _ = ∑ _k ∈ D.divisors, 1 := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro k hk
        have kd := Nat.dvd_of_mem_divisors hk
        have h := layer_parity ha clean (kd.trans da) (sq.squarefree_of_dvd kd)
        unfold Nat.ModEq at h
        omega
  rw [sum_adjusted ha da] at sz
  have sub : signedPrimes D ⊆ signedPrimes a := by rw [signed_sub ha da]; exact filter_subset _ _
  have bd := Finset.card_le_card (sub.trans (H.signed_subset ha))
  have upper := H.root_bound he ev ha
  split_ifs at sz with h3
  · have v : 1 ≤ padicValNat 3 a :=
      (padicValNat_dvd_iff_le ha.pos.ne').mp (by simpa using h3.trans da)
    omega
  · omega

#print axioms exact_order_witness
#print axioms Forest.exponential_bound
end UnitaryCore

/-! Repeated factors of the binary exponent. A quotient of two nested
binary seeds forces an additional root unless the new prime is 1 mod 3.
For the prime 3 we work modulo 4 after removing a single factor 3. -/
namespace UnitaryCore
open Finset

def Clean (a : ℕ) : Prop :=
  ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → ¬r^2 ∣ 1+2^a

lemma nested_seed {a b : ℕ} (ha : Odd a) (h : b ∣ a) : 1+2^b ∣ 1+2^a := by
  obtain ⟨k,hk⟩ := h
  have odd := ha.of_dvd_nat (show k ∣ a by rw [hk]; exact dvd_mul_left _ _)
  rw [hk]
  exact seed_multiple (b := 2) (d := b) (t := k) dvd_rfl odd

lemma Clean.down {a b : ℕ} (h : Clean a) (ha : Odd a) (d : b ∣ a) : Clean b := by
  intro r hr h2 h3 hd
  exact h r hr h2 h3 (hd.trans (nested_seed ha d))

/-- The quotient is r modulo 3, including when the denominator is
a multiple of a high power of 3. No modular cancellation is needed. -/
lemma odd_quotient {x r : ℕ} (hx : x%3=2) (ho : Odd r) :
    ∃ m, 1+x^r = (1+x)*m ∧ m%3=r%3 := by
  obtain ⟨k,rfl⟩ := ho
  induction k with
  | zero => exact ⟨1,by norm_num,by decide⟩
  | succ k ih =>
    obtain ⟨m,hm,res⟩ := ih
    have hd : 3 ∣ 1+x^(2*k+1) := by
      rw [hm]
      exact dvd_mul_of_dvd_left (by omega : 3 ∣ 1+x) m
    refine ⟨m+x^(2*k+1)*(x-1),?_,?_⟩
    · rw [Nat.mul_add (1+x) m,← hm,show 2*(k+1)+1 = 2*k+1+2 by omega,pow_add]
      have h : (1+x)*(x-1)+1=x^2 := by
        have he : x-1+1=x := by omega
        nlinarith only [he, congrArg (fun z => x*z) he]
      nlinarith only [congrArg (fun z => x^(2*k+1)*z) h]
    · rw [Nat.add_mod, Nat.mul_mod]
      have hh : x^(2*k+1)%3 = 2 := by omega
      rw [hh, show (x-1)%3=1 by omega,res]
      omega

lemma mod_four_factor {n : ℕ} (hn : n%4=3) (h3 : ¬3 ∣ n) :
    ∃ q, q.Prime ∧ 3 < q ∧ q ∣ n ∧ q%4=3 := by
  obtain ⟨q,pr,dv,ne⟩ := nontrivial_factor (m := 4) (n := n) (by decide) (by omega) (by omega)
  have ho := Nat.odd_iff.mp ((Nat.odd_iff.mpr (by omega : n%2=1)).of_dvd_nat dv)
  have lp := pr.two_le
  have hn3 : q ≠ 3 := by rintro rfl; contradiction
  exact ⟨q,pr,by omega,dv,by omega⟩

lemma new_supplier {b r : ℕ} (hb : Odd b) (hr : r.Prime) (dr : r ∣ b)
    (nr : r%3 ≠ 1) :
    ∃ q, q.Prime ∧ 3 < q ∧ (1+2^b)*q ∣ 1+2^(b*r) ∧ (q%4=3 ∨ q%3=2) := by
  have x3 : (2^b)%3=2 := by
    have : 3 ∣ 1+2^b := by simpa using nested_seed hb (one_dvd b)
    omega
  have ro := hb.of_dvd_nat dr
  have u := Nat.odd_iff.mp ro
  have r2 := hr.two_le
  have x4 : 4 ∣ 2^b := pow_dvd_pow 2 (show 2 ≤ b by
    have := Nat.le_of_dvd hb.pos dr
    omega)
  rw [pow_mul]
  by_cases eq : r=3
  · subst r
    let v := 2^b / 3
    have hv : 2^b=3*v+2 := by dsimp [v]; omega
    let z := 3*v^2+3*v+1
    have hm : (1+2^b)*(3*z) = 1+(2^b)^3 := by
      dsimp [z]
      rw [hv]
      ring
    have hm' : 3*z + 2^b = (2^b)^2 + 1 := by dsimp [z]; rw [hv]; ring
    have d : 4 ∣ (2^b)^2 := by rw [pow_two]; exact dvd_mul_of_dvd_left x4 _
    have hn : ¬3 ∣ z := by dsimp [z]; omega
    obtain ⟨q,prime,l,dq,res⟩ := mod_four_factor (n := z) (by omega) hn
    refine ⟨q,prime,l,?_,Or.inl res⟩
    rw [← hm]
    exact Nat.mul_dvd_mul dvd_rfl (dvd_mul_of_dvd_right dq _)
  · have r3 : r%3=2 := by
      have nd : ¬3 ∣ r := fun d => eq ((Nat.prime_dvd_prime_iff_eq (by decide) hr).mp d).symm
      omega
    obtain ⟨m,hm,hres⟩ := odd_quotient x3 ro
    have om : Odd m := by
      have de : 2 ∣ (2^b)^r :=
        (show 2 ∣ 2^b by omega).trans (dvd_pow_self _ hr.ne_zero)
      have od : Odd (1+(2^b)^r) := Nat.odd_iff.mpr (by omega)
      rw [hm] at od
      exact (Nat.odd_mul.mp od).2
    obtain ⟨q,prime,dv,lp,res⟩ := bad_factor om (hres.trans r3)
    refine ⟨q,prime,lp,?_,Or.inr res⟩
    rw [hm]
    exact Nat.mul_dvd_mul dvd_rfl dv

lemma roots_mono {b c : ℕ} (S : Finset ℕ) (hc : Odd c) (dv : b ∣ c) : roots b S ⊆ roots c S := by
  intro q hq
  obtain ⟨mem,d,u⟩ := Finset.mem_filter.mp hq
  exact Finset.mem_filter.mpr ⟨mem,d.trans (nested_seed hc dv),u⟩

theorem Forest.more_roots {a b r e : ℕ} {S : Finset ℕ} (H : Forest e a S)
    (ha : Odd a) (clean : Clean a) (div : b*r ∣ a)
    (hr : r.Prime) (dr : r ∣ b) (nr : r%3 ≠ 1) :
    (roots b S).card < (roots (b*r) S).card := by
  have br := ha.of_dvd_nat div
  obtain ⟨q,pr,l,d,hq⟩ := new_supplier (br.of_dvd_nat (dvd_mul_right b r)) hr dr nr
  have dv := (dvd_mul_left q (1+2^b)).trans d
  have mem := H.binary _ pr (by omega) (by omega) (dv.trans (nested_seed ha div))
  have h : q ∈ roots (b*r) S := Finset.mem_filter.mpr ⟨mem,dv,hq⟩
  apply Finset.card_lt_card
  refine ⟨roots_mono S br (dvd_mul_right b r),?_⟩
  intro rev
  have old := (Finset.mem_filter.mp (rev h)).2.1
  apply clean.down ha div q pr (by omega) (by omega)
  rw [pow_two]
  exact (Nat.mul_dvd_mul old dvd_rfl).trans d

#print axioms Forest.more_roots
end UnitaryCore

namespace UnitaryCore
open Finset

/-- Number of copies after the first among the prime divisors of b that
are 2 modulo 3 or equal to 3. -/
def extra (b : ℕ) : ℕ :=
  ∑ r ∈ b.primeFactors, if r%3=1 then 0 else b.factorization r - 1

lemma extra_step {b r : ℕ} (nb : b ≠ 0) (hr : r.Prime) (dr : r ∣ b) (nr : r%3 ≠ 1) :
    (b*r).primeFactors = b.primeFactors ∧ extra (b*r) = extra b + 1 := by
  have mem : r ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨hr,dr,nb⟩
  have sets : (b*r).primeFactors = b.primeFactors := by
    rw [Nat.primeFactors_mul nb hr.ne_zero,hr.primeFactors]
    exact Finset.union_eq_left.mpr (Finset.singleton_subset_iff.mpr mem)
  refine ⟨sets,?_⟩
  unfold extra
  rw [sets]
  have eq1 : (1:ℕ) = ∑ p ∈ b.primeFactors, if p = r then 1 else 0 := by simp [mem]
  conv_rhs => rhs; rw [eq1]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Nat.factorization_mul nb hr.ne_zero, Finsupp.add_apply]
  by_cases heq : p = r
  · subst p
    have := hr.factorization_pos_of_dvd nb dr
    rw [hr.factorization_self,if_neg nr,if_neg nr,if_pos rfl]
    omega
  · rw [Nat.factorization_eq_zero_of_not_dvd
        (show ¬p ∣ r from fun d => heq
          ((Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hp) hr).mp d)),
        if_neg heq,add_zero,add_zero]

theorem Forest.squarefree_layers {a b e : ℕ} {S : Finset ℕ} (H : Forest e a S)
    (ha : Odd a) (clean : Clean a) (ba : b ∣ a) :
    2^b.primeFactors.card ≤ (roots b S).card + 1 + (if 3 ∣ b then 1 else 0) := by
  have hb := ha.of_dvd_nat ba
  let D := ∏ p ∈ b.primeFactors, p
  have sq : Squarefree D := by
    apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro x hx y hy ne
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes
        (Nat.prime_of_mem_primeFactors hx) (Nat.prime_of_mem_primeFactors hy)).mpr ne)
    · intro p hp
      exact (Nat.prime_of_mem_primeFactors hp).prime.squarefree
  have db : D ∣ b := Nat.prod_primeFactors_dvd b
  have sz : 2^b.primeFactors.card ≤ ∑ k ∈ D.divisors, adjusted b k := by
    rw [← Nat.primeFactors_prod_primeFactors b, ← num_divisors sq]
    calc
      _ = ∑ _k ∈ D.divisors, 1 := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro k hk
        have kd := Nat.dvd_of_mem_divisors hk
        have h := layer_parity hb (clean.down ha ba) (kd.trans db) (sq.squarefree_of_dvd kd)
        unfold Nat.ModEq at h
        omega
  rw [sum_adjusted hb db] at sz
  have sub : signedPrimes D ⊆ signedPrimes b := by rw [signed_sub hb db]; exact filter_subset _ _
  have sub' : signedPrimes b ⊆ roots b S := by
    intro p h
    obtain ⟨hp,hm⟩ := Finset.mem_filter.mp h
    obtain ⟨pr,lp,ix⟩ := (mem_cofactor hb).mp hp
    have d := (order_test hb p).mp ix
    exact Finset.mem_filter.mpr ⟨H.binary p pr (by omega) (by omega)
      (d.trans (nested_seed ha ba)),d,Or.inl hm⟩
  have bd := Finset.card_le_card (sub.trans sub')
  have h3 : 3 ∣ D → 3 ∣ b := fun h => h.trans db
  split_ifs at * <;> omega

theorem Forest.layers {a b e : ℕ} {S : Finset ℕ} (H : Forest e a S)
    (ha : Odd a) (clean : Clean a) (ba : b ∣ a) :
    2^b.primeFactors.card + extra b ≤ (roots b S).card + 1 + (if 3 ∣ b then 1 else 0) := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    have nb := (ha.of_dvd_nat ba).pos.ne'
    by_cases rep : ∃ r, r.Prime ∧ r%3 ≠ 1 ∧ r*r ∣ b
    · obtain ⟨r,hr,nr,k,eq⟩ := rep
      let c := r*k
      have hc : b = c*r := by dsimp [c]; rw [eq]; ring
      have dc : c ∣ b := hc ▸ dvd_mul_right _ _
      have dr : r ∣ c := dvd_mul_right _ _
      have ca := dc.trans ba
      have pos := (ha.of_dvd_nat ca).pos
      have lt : c < b := by rw [hc]; simpa using Nat.mul_lt_mul_of_pos_left hr.one_lt pos
      have old := ih c lt ca
      have new := H.more_roots ha clean (hc ▸ ba : c*r ∣ a) hr dr nr
      obtain ⟨fac,ext⟩ := extra_step pos.ne' hr dr nr
      have h3 : 3 ∣ c → 3 ∣ c*r := fun h => dvd_mul_of_dvd_left h r
      rw [hc,fac,ext]
      split_ifs at * <;> omega
    · have eq : extra b = 0 := by
        apply Finset.sum_eq_zero
        intro p hp
        split_ifs with h
        · rfl
        · have pr := Nat.prime_of_mem_primeFactors hp
          have lt : b.factorization p < 2 := by
            by_contra! big
            have hsq := (pr.pow_dvd_iff_le_factorization nb).mpr big
            exact rep ⟨p,pr,h,by simpa [pow_two] using hsq⟩
          omega
      rw [eq,add_zero]
      exact H.squarefree_layers ha clean ba

/-- A necessary condition for H3. The bound counts all squarefree orders,
then counts extra prime powers at 3 and at primes congruent to 2 modulo 3. -/
theorem Forest.weighted {a e : ℕ} {S : Finset ℕ} (H : Forest e a S)
    (he : 0 < e) (ev : Even e) (ha : Odd a) (clean : Clean a) :
    2^a.primeFactors.card + extra a + 1 + (padicValNat 3 a - 1) ≤ e := by
  have hl := H.layers ha clean (dvd_refl a)
  have hu := H.root_bound he ev ha
  split_ifs at hl with h
  · have v : 1 ≤ padicValNat 3 a :=
      (padicValNat_dvd_iff_le ha.pos.ne').mp (by simpa using h)
    omega
  · omega

#print axioms Forest.layers
#print axioms Forest.weighted
end UnitaryCore

/-!
# What remains to bound in the Mersenne-leaf problem

Credit for the prime-forest viewpoint goes to futurum-dev (#65946) and
the earlier work of VestigeClub and adammcarter. See also the order and
component arguments in the Cunningham reductions. Here children are counted
as a subset of S, with no multiplicities and with 2 and 3 omitted.
-/
namespace UnitaryCore
open Finset

def seeds (e a : ℕ) (S : Finset ℕ) := S.filter (fun p => p ∣ (1+2^a)*(1+3^e))
def kids (S : Finset ℕ) (q : ℕ) := S.filter (fun p => p ∣ 1+q)
def tips (S : Finset ℕ) := S.filter (fun p => (kids S p).card = 0)
def splits (S : Finset ℕ) := ∑ q ∈ S, ((kids S q).card-1)
def leaves (S : Finset ℕ) := S.filter (fun p => ordCompl[2] (1+p) = 1)
def residual (a : ℕ) (S : Finset ℕ) := S.filter (fun p => p ∣ 1+2^a ∧ p%24=1)

lemma Forest.incoming {e a p : ℕ} {S : Finset ℕ} (H : Forest e a S) (hp : p ∈ S) :
    (S.filter (fun q => p ∣ 1+q)).card + (if p ∣ (1+2^a)*(1+3^e) then 1 else 0) = 1 := by
  by_cases h : p ∣ (1+2^a)*(1+3^e)
  · have em : S.filter (fun q => p ∣ 1+q) = ∅ :=
      Finset.filter_eq_empty_iff.mpr (fun q hq => H.seed_separate hp hq h)
    simp [em,h]
  have pr := H.primes p hp
  have d := Finset.dvd_prod_of_mem (fun n : ℕ => n) hp
  have d' : p ∣ (1+2^a)*(1+3^e)*(∏ q ∈ S, (1+q)) := by
    rw [H.eqn]
    exact dvd_mul_of_dvd_right d _
  obtain ⟨q,hq,dd⟩ := (pr.prime.dvd_finsetProd_iff (fun n : ℕ => 1+n)).mp
      ((pr.dvd_mul.mp d').resolve_left h)
  have lp := H.large p hp
  have h2 : p.Coprime 2 := (Nat.coprime_primes pr (by decide)).mpr (by omega)
  have h3 : p.Coprime 3 := (Nat.coprime_primes pr (by decide)).mpr (by omega)
  have eq : S.filter (fun r => p ∣ 1+r) = {q} := by
    ext r
    rw [Finset.mem_filter,Finset.mem_singleton]
    constructor
    · intro hr
      exact H.toHyp.unique hr.1 hq pr (h2.mul_left h2) (h3.mul_left h3) hr.2 dd
    · rintro rfl
      exact ⟨hq,dd⟩
  simp [eq,h]

theorem Forest.tip_identity {e a : ℕ} {S : Finset ℕ} (H : Forest e a S) :
    (tips S).card = (seeds e a S).card + splits S := by
  have edge : (∑ q ∈ S, (kids S q).card) + (seeds e a S).card = S.card := by
    simp only [kids,seeds,Finset.card_filter]
    rw [Finset.sum_comm,← Finset.sum_add_distrib]
    calc
      _ = ∑ _p ∈ S, (1:ℕ) := by
        apply Finset.sum_congr rfl
        intro p hp
        simpa only [Finset.card_filter] using H.incoming hp
      _ = _ := by simp
  have vertex : (∑ q ∈ S, (kids S q).card) + (tips S).card = S.card + splits S := by
    unfold tips splits
    rw [Finset.card_filter,← Finset.sum_add_distrib]
    calc
      _ = ∑ q ∈ S, (1 + ((kids S q).card - 1)) := by
        apply Finset.sum_congr rfl
        intro q _
        split_ifs <;> omega
      _ = _ := by simp [Finset.sum_add_distrib]
  omega

lemma Forest.leaf_tip {e a : ℕ} {S : Finset ℕ} (H : Forest e a S) :
    leaves S ⊆ tips S := by
  intro p hp
  obtain ⟨mp,mo⟩ := Finset.mem_filter.mp hp
  refine Finset.mem_filter.mpr ⟨mp, Finset.card_eq_zero.mpr ?_⟩
  apply Finset.filter_eq_empty_iff.mpr
  intro q hq dq
  have eq := Nat.ordProj_mul_ordCompl_eq_self (1+p) 2
  rw [mo, mul_one] at eq
  rw [← eq] at dq
  have h := (H.primes q hq).dvd_of_dvd_pow dq
  have := Nat.le_of_dvd (by decide : 0 < 2) h
  have := H.large q hq
  omega

lemma Forest.tip_cover {e a : ℕ} {S : Finset ℕ} (H : Forest e a S) :
    tips S ⊆ leaves S ∪ bad S := by
  intro p hp
  obtain ⟨mp,eq⟩ := Finset.mem_filter.mp hp
  by_cases leaf : ordCompl[2] (1+p) = 1
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨mp,leaf⟩)
  obtain ⟨q,pr,d⟩ := Nat.exists_prime_and_dvd leaf
  have dq := d.trans (Nat.ordCompl_dvd (1+p) 2)
  have h2 : q ≠ 2 := by
    rintro rfl
    exact Nat.not_dvd_ordCompl (n := 1+p) (by decide) (by omega) d
  by_cases h3 : q=3
  · subst q
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨mp,by omega⟩)
  have mq := H.toHyp.successor mp pr ((Nat.coprime_primes pr (by decide)).mpr h2)
    ((Nat.coprime_primes pr (by decide)).mpr h3) dq
  have h : q ∈ kids S p := Finset.mem_filter.mpr ⟨mq,dq⟩
  rw [Finset.card_eq_zero.mp eq] at h
  simp at h

#print axioms Forest.tip_identity
#print axioms Forest.tip_cover
end UnitaryCore

namespace UnitaryCore
open Finset

lemma binary_one {q a : ℕ} (hq : q.Prime) (ha : Odd a) (h4 : q%4 = 1)
    (div : q ∣ 1+2^a) : q%8 = 1 := by
  by_contra not1
  have h5 : q%8 = 5 := by omega
  let : Fact q.Prime := ⟨hq⟩
  have chi : legendreSym q 2 = -1 := by
    rw [legendreSym.at_two (by omega), ZMod.χ₈_nat_eq_if_mod_eight]
    simp [h5, show q%2 ≠ 0 by omega]
  have hh := legendreSym.eq_pow q (2 : ℤ)
  rw [chi] at hh
  have hpow : (2 : ZMod q)^(q/2) = -1 := by simpa using hh.symm
  have hd := (ZMod.natCast_eq_zero_iff _ _).mpr div
  push_cast at hd
  have neg : (2 : ZMod q)^a = -1 := eq_neg_of_add_eq_zero_right hd
  have ht : Even (q/2) := ⟨q/4, by omega⟩
  have contra : (-1 : ZMod q) = 1 := by
    calc
      (-1 : ZMod q) = (-1 : ZMod q)^a := ha.neg_one_pow.symm
      _ = 1 := by rw [← hpow, ← pow_mul, mul_comm, pow_mul, neg, ht.neg_one_pow]
  have two : (2 : ZMod q) = 0 := by rw [show (2 : ZMod q) = 1+1 by norm_num, ← neg_eq_iff_add_eq_zero, contra]
  have dv : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using two)
  have := Nat.le_of_dvd (by decide : 0 < 2) dv
  omega

lemma Forest.seed_cover {e a : ℕ} {S : Finset ℕ} (H : Forest e a S) (ha : Odd a) :
    seeds e a S ⊆ (residual a S ∪ roots a S) ∪ (1+3^e).primeFactors := by
  intro p hp
  obtain ⟨mp,d⟩ := Finset.mem_filter.mp hp
  have pr := H.primes p mp
  have lp := H.large p mp
  rcases pr.dvd_mul.mp d with db|dt
  · apply Finset.mem_union_left
    by_cases pay : p%4=3 ∨ p%3=2
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨mp,db,pay⟩)
    have odd := Nat.odd_iff.mp (pr.odd_of_ne_two (by omega))
    have h8 := binary_one pr ha (by omega) db
    have nd3 : ¬ 3 ∣ p := fun x => (by omega : 3 ≠ p)
      ((Nat.prime_dvd_prime_iff_eq (by decide) pr).mp x)
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨mp,db,by omega⟩)
  · exact Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨pr,dt,by positivity⟩)

theorem Forest.leaf_estimates {e a : ℕ} {S : Finset ℕ} (H : Forest e a S)
    (he : 0 < e) (ev : Even e) (ha : Odd a) :
    (leaves S).card ≤ (residual a S).card + splits S + e + (1+3^e).primeFactors.card ∧
    (residual a S).card + splits S ≤ (leaves S).card + e := by
  have lower := Finset.card_le_card H.leaf_tip
  have upper := (Finset.card_le_card H.tip_cover).trans (Finset.card_union_le _ _)
  have sb := (Finset.card_le_card (H.seed_cover ha)).trans (Finset.card_union_le _ _)
  have ub := Finset.card_union_le (residual a S) (roots a S)
  have rb := H.root_bound he ev ha
  have eb := H.budget ha
  have tipsum := H.tip_identity
  have sub : residual a S ⊆ seeds e a S := by
    intro p hp
    obtain ⟨mp,d,_⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨mp,dvd_mul_of_dvd_left d _⟩
  have := Finset.card_le_card sub
  constructor <;> omega

#print axioms Forest.leaf_estimates
end UnitaryCore

/-! The declaration H3 is copied verbatim from AaronChapman's #219757,
upstream git blob 41334283a3e485d60c671c02c7909e3c937828c6. -/
namespace UnitaryCore
open Finset

def H3 : Prop :=
  ∀ e : ℕ, 8 ≤ e → Even e →
    (1 + 3 ^ e) % 4 = 2 →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → ¬ r ^ 2 ∣ 1 + 3 ^ e) →
    ∃ L : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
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
      (S.filter (fun t => ordCompl[2] (1 + t) = 1)).card ≤ L

def Uniform (f : ℕ → Finset ℕ → ℕ) : Prop :=
  ∀ e : ℕ, 8 ≤ e → Even e →
    (1 + 3 ^ e) % 4 = 2 →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → ¬ r ^ 2 ∣ 1 + 3 ^ e) →
    ∃ L : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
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
      f a S ≤ L
lemma from_registered {e a : ℕ} {S : Finset ℕ}
    (pr : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (bin : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 3 → p ∣ 1+2^a → p ∈ S)
    (ter : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 3 → p ∣ 1+3^e → p ∈ S)
    (eq : (1+2^a)*(1+3^e)*(∏ p ∈ S, (1+p)) = 2^(a+1)*3^e*(∏ p ∈ S, p)) :
    Forest e a S := by
  refine ⟨⟨⟨fun p hp => (pr p hp).1,ter,eq⟩,bin⟩,?_⟩
  intro p hp
  obtain ⟨prime,n2,n3⟩ := pr p hp
  have := prime.two_le
  omega

def RootBound := Uniform (fun a S => (residual a S).card)
def SplitBound := Uniform (fun _ S => splits S)

/-- Exact equivalence. Neither of the uniform bounds on the right
is assumed anywhere in the structural estimates above. -/
theorem registered_equivalence : H3 ↔ RootBound ∧ SplitBound := by
  constructor
  · intro sol
    constructor
    · intro e he ev h4 hc
      obtain ⟨L,hl⟩ := sol e he ev h4 hc
      refine ⟨L+e,?_⟩
      intro a S ha odd clean sep card sub pr cap bin ter eq
      have b := hl a S ha odd clean sep card sub pr cap bin ter eq
      change (leaves S).card ≤ L at b
      have h := ((from_registered pr bin ter eq).leaf_estimates (by omega) ev odd).2
      change (residual a S).card ≤ L+e
      omega
    · intro e he ev h4 hc
      obtain ⟨L,hl⟩ := sol e he ev h4 hc
      refine ⟨L+e,?_⟩
      intro a S ha odd clean sep card sub pr cap bin ter eq
      have b := hl a S ha odd clean sep card sub pr cap bin ter eq
      change (leaves S).card ≤ L at b
      have h := ((from_registered pr bin ter eq).leaf_estimates (by omega) ev odd).2
      change splits S ≤ L+e
      omega
  · rintro ⟨rb,sb⟩ e he ev h4 hc
    obtain ⟨R,hr⟩ := rb e he ev h4 hc
    obtain ⟨B,hb⟩ := sb e he ev h4 hc
    refine ⟨R+B+e+(1+3^e).primeFactors.card,?_⟩
    intro a S ha odd clean sep card sub pr cap bin ter eq
    have br := hr a S ha odd clean sep card sub pr cap bin ter eq
    have bs := hb a S ha odd clean sep card sub pr cap bin ter eq
    change (residual a S).card ≤ R at br
    change splits S ≤ B at bs
    apply ((from_registered pr bin ter eq).leaf_estimates (by omega) ev odd).1.trans
    omega

#print axioms registered_equivalence
end UnitaryCore
