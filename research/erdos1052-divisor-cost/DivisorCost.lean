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

/-!
# Allocating a product identity by its source factors

For the ternary Mersenne-leaf problem in AaronChapman's #219757. The
component viewpoint is due to futurum-dev (#65946) with earlier work
by VestigeClub and adammcarter. Compare OMA.ResidualGaussian.split in
the Cunningham order reductions. Here an induction transfers a forced
prime from the right to the left and needs no reachability library.
-/
namespace UnitaryCore
open Finset

structure Packet (x k j : ℕ) (T : Finset ℕ) : Prop where
  prime : ∀ p ∈ T, p.Prime
  big : ∀ p ∈ T, 3 < p
  eqn : x * (∏ p ∈ T, (1+p)) = 2^k * 3^j * (∏ p ∈ T, p)

lemma Forest.whole {a e : ℕ} {S : Finset ℕ} (H : Forest e a S) :
    Packet ((1+2^a)*(1+3^e)) (a+1) e S :=
  ⟨H.primes,H.large,H.eqn⟩

/-- Split a source, also splitting its available powers of two and three. -/
theorem Packet.split {k j x y : ℕ} {S : Finset ℕ} (H : Packet (x*y) k j S) :
    ∃ T U : Finset ℕ, T ⊆ S ∧ U ⊆ S ∧ Disjoint T U ∧ T ∪ U = S ∧
      ∃ i l : ℕ, i ≤ k ∧ l ≤ j ∧ Packet x i l T ∧ Packet y (k-i) (j-l) U := by
  classical
  induction S using Finset.strongInductionOn generalizing x with
  | _ S ih =>
    by_cases ex : ∃ p ∈ S, p ∣ x
    · obtain ⟨p,hp,d⟩ := ex
      obtain ⟨z,hz⟩ := d
      have np := (H.prime p hp).pos
      have pr := H.prime
      have large := H.big
      have eq := H.eqn
      rw [hz, ← Finset.mul_prod_erase S (fun n : ℕ => 1+n) hp,
        ← Finset.mul_prod_erase S (fun n : ℕ => n) hp] at eq
      have sub := Finset.erase_subset p S
      have smaller : Packet ((z*(1+p))*y) k j (S.erase p) := by
        refine ⟨fun q h => pr q (sub h), fun q h => large q (sub h), ?_⟩
        apply Nat.eq_of_mul_eq_mul_left np
        convert eq using 1 <;> ring
      obtain ⟨T,U,t,u,disj,un,i,l,ik,lj,b,c⟩ :=
        ih _ (Finset.erase_ssubset hp) smaller
      have pt : p ∉ T := fun h => (Finset.mem_erase.mp (t h)).1 rfl
      have pu : p ∉ U := fun h => (Finset.mem_erase.mp (u h)).1 rfl
      have subT := Finset.insert_subset hp (t.trans sub)
      refine ⟨insert p T,U,subT,u.trans sub,?_,?_,i,l,ik,lj,?_,c⟩
      · exact Finset.disjoint_insert_left.mpr ⟨pu,disj⟩
      · rw [Finset.insert_union,un,Finset.insert_erase hp]
      · refine ⟨fun q h => pr q (subT h),fun q h => large q (subT h),?_⟩
        rw [hz, Finset.prod_insert pt, Finset.prod_insert pt]
        calc
          _ = p * (z*(1+p)*(∏ q ∈ T, (1+q))) := by ring
          _ = _ := by rw [b.eqn]; ring
    · have cop : x.Coprime (∏ q ∈ S, q) := by
        refine Nat.coprime_prod_right_iff.mpr (fun q hq => ?_)
        exact ((H.prime q hq).coprime_iff_not_dvd.mpr (fun d => ex ⟨q,hq,d⟩)).symm
      have dx : x ∣ 2^k*3^j := by
        apply cop.dvd_of_dvd_mul_right
        rw [← H.eqn]
        exact dvd_mul_of_dvd_left (dvd_mul_right x y) _
      obtain ⟨s,t,ds,dt,hx⟩ := exists_dvd_and_dvd_of_dvd_mul dx
      obtain ⟨i,ik,si⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ds
      obtain ⟨l,lj,tl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp dt
      rw [si,tl] at hx
      refine ⟨∅,S,empty_subset _,Subset.rfl,by simp,by simp,i,l,ik,lj,
        ⟨by simp,by simp,by simpa using hx⟩,⟨H.prime,H.big,?_⟩⟩
      have pos : 0 < x := by rw [hx]; positivity
      apply Nat.eq_of_mul_eq_mul_left pos
      rw [← mul_assoc, H.eqn]
      rw [hx]
      have p2 : 2^i*2^(k-i) = (2:ℕ)^k := by rw [← pow_add, Nat.add_sub_of_le ik]
      have p3 : 3^l*3^(j-l) = (3:ℕ)^j := by rw [← pow_add, Nat.add_sub_of_le lj]
      rw [← p2, ← p3]
      ring

lemma Packet.posprod {k j x : ℕ} {S : Finset ℕ} (H : Packet x k j S) :
    0 < ∏ p ∈ S, p := Finset.prod_pos (fun p hp => (H.prime p hp).pos)

lemma Packet.positive {k j x : ℕ} {S : Finset ℕ} (H : Packet x k j S) :
    0 < x := by
  have hp : 0 < x*(∏ p ∈ S, (1+p)) := by rw [H.eqn]; exact Nat.mul_pos (by positivity) H.posprod
  exact Nat.pos_of_mul_pos_right hp

lemma Packet.coprime3 {k j x : ℕ} {S : Finset ℕ} (H : Packet x k j S) :
    Nat.Coprime 3 (∏ p ∈ S, p) := by
  apply Nat.coprime_prod_right_iff.mpr
  intro p h
  exact (Nat.coprime_primes (by decide) (H.prime p h)).mpr (ne_of_lt (H.big p h))

lemma Packet.pure_no3 {k x : ℕ} {S : Finset ℕ} (H : Packet x k 0 S) :
    ¬ 3 ∣ x*(∏ p ∈ S, (1+p)) := by
  rw [H.eqn,pow_zero,mul_one]
  exact Nat.prime_three.coprime_iff_not_dvd.mp
    (((by decide : Nat.Coprime 3 2).pow_right k).mul_right H.coprime3)

lemma Packet.closed {k j x q p : ℕ} {S : Finset ℕ} (H : Packet x k j S)
    (hq : q ∈ S) (hp : p.Prime) (lp : 3 < p) (dp : p ∣ 1+q) : p ∈ S := by
  have dd : p ∣ 2^k*3^j*(∏ r ∈ S, r) := by
    rw [← H.eqn]
    exact dvd_mul_of_dvd_right (dp.trans (Finset.dvd_prod_of_mem (fun n : ℕ => 1+n) hq)) _
  have c2 : p.Coprime 2 := (Nat.coprime_primes hp (by decide)).mpr (by omega)
  have c3 : p.Coprime 3 := (Nat.coprime_primes hp (by decide)).mpr (by omega)
  have d := ((c2.pow_right k).mul_right (c3.pow_right j)).dvd_of_dvd_mul_left dd
  obtain ⟨r,hr,dv⟩ := (hp.prime.dvd_finsetProd_iff (fun n : ℕ => n)).mp d
  exact (Nat.prime_dvd_prime_iff_eq hp (H.prime r hr)).mp dv ▸ hr

lemma Packet.one_parent {k j x p q r : ℕ} {S : Finset ℕ} (H : Packet x k j S)
    (hp : p ∈ S) (hq : q ∈ S) (hr : r ∈ S)
    (dq : p ∣ 1+q) (dr : p ∣ 1+r) : q = r := by
  by_contra ne
  have sub : ({q,r} : Finset ℕ) ⊆ S := by
    intro v hv
    simp only [Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl|rfl <;> assumption
  have d : p*p ∣ 2^k*3^j*(∏ v ∈ S, v) := by
    rw [← H.eqn]
    apply dvd_mul_of_dvd_right
    apply dvd_trans _ (Finset.prod_dvd_prod_of_subset _ _ (fun n : ℕ => 1+n) sub)
    rw [Finset.prod_insert (by simpa using ne : q ∉ ({r} : Finset ℕ)),Finset.prod_singleton]
    exact Nat.mul_dvd_mul dq dr
  have pr := H.prime p hp
  have lp := H.big p hp
  have c2 : p.Coprime 2 := (Nat.coprime_primes pr (by decide)).mpr (by omega)
  have c3 : p.Coprime 3 := (Nat.coprime_primes pr (by decide)).mpr (by omega)
  have c := (c2.pow_right k).mul_right (c3.pow_right j)
  have sq : Squarefree (∏ v ∈ S, v) := by
    apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro v hv w hw diff
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (H.prime _ hv) (H.prime _ hw)).mpr diff)
    · exact fun v hv => (H.prime v hv).prime.squarefree
  exact Nat.squarefree_iff_prime_squarefree.mp sq p pr ((c.mul_left c).dvd_of_dvd_mul_left d)

#print axioms Packet.split
#print axioms Packet.one_parent
end UnitaryCore

/-! A multiplicative estimate on a whole prime forest. Each nonterminal
provides one distinct child, so their factors can be compared simultaneously.
This is related to the path estimates by adammcarter in the earlier 1052
reductions, but we use just a one-level injection here. -/
namespace UnitaryCore
open Finset

def ratio (q : ℕ) : ℚ := q / ((q:ℚ)+1)
def weight (q : ℕ) : ℚ := ((q:ℚ)-1)/q
def endpoint (q : ℕ) : ℚ := 1 - 2/((q:ℚ)+1)
def invAb (S : Finset ℕ) : ℚ := ∏ p ∈ S, ratio p

lemma ratio_pos {q : ℕ} (h : 3 < q) : 0 < ratio q := by unfold ratio; positivity
lemma ratio_le (q : ℕ) : ratio q ≤ 1 := by
  unfold ratio
  exact (div_le_iff₀ (by positivity)).mpr (by linarith)
lemma weight_pos {q : ℕ} (h : 3 < q) : 0 < weight q := by
  have hq : (3:ℚ) < q := by exact_mod_cast h
  unfold weight
  exact div_pos (by linarith) (by linarith)
lemma weight_le {q : ℕ} (h : 3 < q) : weight q ≤ 1 := by
  unfold weight
  exact (div_le_iff₀ (by positivity)).mpr (by linarith)
lemma endpoint_eq {q : ℕ} (h : 3 < q) : endpoint q = weight q * ratio q := by
  unfold endpoint weight ratio
  have : 0 < (q:ℚ) := by positivity
  field_simp
  ring

lemma Packet.invAb_eq {x k j : ℕ} {S : Finset ℕ} (H : Packet x k j S) :
    invAb S = (x:ℚ)/(2^k*3^j) := by
  have a : (x:ℚ) * (∏ p ∈ S, (1+(p:ℚ))) =
      2^k*3^j*(∏ p ∈ S, (p:ℚ)) := by
    have h := congrArg (fun n : ℕ => (n:ℚ)) H.eqn
    push_cast at h
    exact h
  have b : (0:ℚ) < ∏ p ∈ S, ((p:ℚ)+1) := Finset.prod_pos (fun _ _ => by positivity)
  unfold invAb ratio
  rw [Finset.prod_div_distrib,div_eq_div_iff b.ne' (by positivity)]
  simpa only [add_comm, mul_comm, mul_left_comm, mul_assoc] using a.symm

lemma Packet.invAb_le {x k j : ℕ} {S : Finset ℕ} (H : Packet x k j S) :
    invAb S ≤ 1 := Finset.prod_le_one (fun p hp => (ratio_pos (H.big p hp)).le) (fun _ _ => ratio_le _)

lemma Packet.invAb_le_factor {x k j p : ℕ} {S : Finset ℕ} (H : Packet x k j S)
    (hp : p ∈ S) : invAb S ≤ ratio p := by
  simpa [invAb] using (Finset.prod_le_prod_of_subset_of_le_one (f := ratio)
    (singleton_subset_iff.mpr hp) (fun q h => (ratio_pos (H.big q h)).le) (fun _ _ _ => ratio_le _))

lemma Packet.edge_weight {x k j q p : ℕ} {S : Finset ℕ} (H : Packet x k j S)
    (hp : p ∈ S) (hq : q ∈ S) (div : p ∣ 1+q) : weight p ≤ endpoint q := by
  have qo := (H.prime q hq).odd_of_ne_two (by have := H.big q hq; omega)
  have po := (H.prime p hp).odd_of_ne_two (by have := H.big p hp; omega)
  have q2 := Nat.odd_iff.mp qo
  have dv := (Nat.coprime_two_left.mpr po).mul_dvd_of_dvd_of_dvd (by omega : 2 ∣ 1+q) div
  have le : (2:ℚ)*p ≤ 1+q := by exact_mod_cast Nat.le_of_dvd (by omega : 0 < 1+q) dv
  have pp : 0 < (p:ℚ) := by exact_mod_cast (H.prime p hp).pos
  unfold weight endpoint
  field_simp
  linarith

lemma Packet.endpoint_prod {x k j : ℕ} {S : Finset ℕ} (H : Packet x k j S) :
    (∏ p ∈ tips S, endpoint p) ≤ invAb S := by
  classical
  let N := S \ tips S
  have ns : N ⊆ S := Finset.sdiff_subset
  have ts : tips S ⊆ S := Finset.filter_subset _ _
  have child : ∀ q ∈ N, ∃ p, p ∈ S ∧ p ∣ 1+q := by
    intro q hq
    have ne : (kids S q).card ≠ 0 := fun he =>
      (mem_sdiff.mp hq).2 (mem_filter.mpr ⟨ns hq,he⟩)
    obtain ⟨p,hp⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero ne)
    exact ⟨p,mem_filter.mp hp⟩
  choose! f hf using child
  have fi : Set.InjOn f ↑N := by
    intro q hq r hr e
    have d := (hf q hq).2
    rw [e] at d
    exact H.one_parent (hf r hr).1 (ns hq) (ns hr) d (hf r hr).2
  have sub : N.image f ⊆ S := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    exact (hf q hq).1
  have main : (∏ p ∈ S, weight p) ≤ ∏ q ∈ N, endpoint q := by
    apply le_trans (Finset.prod_le_prod_of_subset_of_le_one sub
      (fun p hp => (weight_pos (H.big p hp)).le) (fun p hp _ => weight_le (H.big p hp)))
    rw [Finset.prod_image fi]
    exact Finset.prod_le_prod (fun q hq => (weight_pos (H.big _ (hf q hq).1)).le)
      (fun q hq => H.edge_weight (hf q hq).1 (ns hq) (hf q hq).2)
  have pos : (0:ℚ) < ∏ p ∈ S, weight p :=
    Finset.prod_pos (fun p hp => weight_pos (H.big p hp))
  apply le_of_mul_le_mul_left _ pos
  calc
    _ ≤ (∏ q ∈ N, endpoint q) * ∏ p ∈ tips S, endpoint p := by
      apply mul_le_mul_of_nonneg_right main
      apply Finset.prod_nonneg
      intro p hp
      have b := H.big p (ts hp)
      rw [endpoint_eq b]
      exact mul_nonneg (weight_pos b).le (ratio_pos b).le
    _ = ∏ p ∈ S, endpoint p := Finset.prod_sdiff ts
    _ = _ := by
      unfold invAb
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl (fun p hp => endpoint_eq (H.big p hp))

/-- Elementary product lower bound, in the form of the union bound.
Compare product_lower in the Cunningham order reduction. -/
lemma product_union {T : Finset ℕ} (z : ℕ → ℚ) (nn : ∀ i ∈ T, 0 ≤ z i) (le : ∀ i ∈ T, z i ≤ 1) :
    1 - ∑ i ∈ T, z i ≤ ∏ i ∈ T, (1-z i) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hx ih =>
    have p := nn i (Finset.mem_insert_self ..)
    have q := le i (Finset.mem_insert_self ..)
    have n (j) (h : j ∈ T) := nn j (Finset.mem_insert_of_mem h)
    have l (j) (h : j ∈ T) := le j (Finset.mem_insert_of_mem h)
    rw [Finset.sum_insert hx, Finset.prod_insert hx]
    have h := mul_le_mul_of_nonneg_left (ih n l) (sub_nonneg.mpr q)
    nlinarith only [h, mul_nonneg p (Finset.sum_nonneg n)]

theorem Packet.endpoint_sum {x k j : ℕ} {S : Finset ℕ} (H : Packet x k j S) :
    1 - (∑ p ∈ tips S, (2:ℚ)/((p:ℚ)+1)) ≤ invAb S := by
  apply le_trans _ H.endpoint_prod
  apply product_union (fun p : ℕ => (2:ℚ)/(p+1)) (fun p _ => by positivity)
  intro p hp
  have h : (3:ℚ) < p := by exact_mod_cast H.big p (mem_filter.mp hp).1
  exact (div_le_iff₀ (by positivity)).mpr (by linarith)

#print axioms Packet.endpoint_sum
end UnitaryCore

/-! Mersenne leaves have odd, pairwise different exponents. This gives
a geometric tail of ratio at most 1/4, even if all odd exponents are used.
Compare the general chain tail_bound in adammcarter's earlier work. -/
namespace UnitaryCore
open Finset

lemma Packet.pure_leaf {x k p : ℕ} {S : Finset ℕ}
    (H : Packet x k 0 S) (hp : p ∈ tips S) :
    ∃ m : ℕ, Odd m ∧ 3 ≤ m ∧ 1+p = 2^m := by
  obtain ⟨mem,empty⟩ := Finset.mem_filter.mp hp
  have pow : ordCompl[2] (1+p) = 1 := by
    by_contra ne
    obtain ⟨q,pr,d⟩ := Nat.exists_prime_and_dvd ne
    have dq := d.trans (Nat.ordCompl_dvd (1+p) 2)
    have n2 : q ≠ 2 := by
      rintro rfl
      exact Nat.not_dvd_ordCompl (n := 1+p) (by decide) (by omega) d
    have n3 : q ≠ 3 := by
      rintro rfl
      exact H.pure_no3 (dvd_mul_of_dvd_right
        (dq.trans (Finset.dvd_prod_of_mem (fun t : ℕ => 1+t) mem)) _)
    have := pr.two_le
    have hq := H.closed mem pr (by omega) dq
    have hin : q ∈ kids S p := Finset.mem_filter.mpr ⟨hq,dq⟩
    rw [Finset.card_eq_zero.mp empty] at hin
    simp at hin
  let m := (1+p).factorization 2
  have eq : 2^m = 1+p := by
    simpa only [pow, Nat.mul_one] using Nat.ordProj_mul_ordCompl_eq_self (1+p) 2
  have pm : m.Prime := by
    have h : p = mersenne m := by unfold mersenne; omega
    exact Nat.Prime.of_mersenne (h ▸ H.prime p mem)
  have ne : m ≠ 2 := by
    have := H.big p mem
    intro h
    rw [h] at eq
    omega
  have := pm.two_le
  exact ⟨m,pm.odd_of_ne_two ne,by omega,eq.symm⟩

lemma Packet.tips_gap {x k p q : ℕ} {S : Finset ℕ}
    (H : Packet x k 0 S) (hp : p ∈ tips S) (hq : q ∈ tips S) (lt : p<q) :
    4*(1+p) ≤ 1+q := by
  obtain ⟨m,om,_,em⟩ := H.pure_leaf hp
  obtain ⟨n,on',_,en⟩ := H.pure_leaf hq
  have a : m<n := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0<2) h
    omega
  have h := Nat.odd_iff.mp om
  have h' := Nat.odd_iff.mp on'
  rw [em,en,show 4*(2:ℕ)^m=2^(m+2) by ring]
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- The sum of the endpoint deficits is at most 4/3 times its first term. -/
lemma quarter_tail (T : Finset ℕ) (a : ℕ) (pa : 0 < a)
    (lo : ∀ p ∈ T, a ≤ 1+p)
    (gap : ∀ p ∈ T, ∀ q ∈ T, p<q → 4*(1+p) ≤ 1+q) :
    (∑ p ∈ T, (2:ℚ)/((p:ℚ)+1)) ≤ (8:ℚ)/(3*a) := by
  classical
  induction T using Finset.strongInductionOn generalizing a with
  | _ T ih =>
    by_cases ne : T.Nonempty
    · let p := T.min' ne
      have hp : p ∈ T := T.min'_mem ne
      have sub := Finset.erase_subset p T
      have low : ∀ q ∈ T.erase p, 4*a ≤ 1+q := by
        intro q hq
        have pq : p ≤ q := Finset.min'_le T q (sub hq)
        have nq := (Finset.mem_erase.mp hq).1
        have := gap p hp q (sub hq) (by omega)
        have := lo p hp
        omega
      have smaller := ih _ (Finset.erase_ssubset hp) (4*a) (by positivity) low
        (fun q hq r hr => gap q (sub hq) r (sub hr))
      have bound : (a:ℚ) ≤ (p:ℚ)+1 := by exact_mod_cast (show a ≤ p+1 by have := lo p hp; omega)
      have term : (2:ℚ)/(p+1) ≤ 2/a := by
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity) bound
      rw [← Finset.add_sum_erase T _ hp]
      apply (add_le_add term smaller).trans
      push_cast
      have : (0:ℚ) < a := by positivity
      apply le_of_eq
      field_simp
      ring
    · rw [Finset.not_nonempty_iff_eq_empty.mp ne,Finset.sum_empty]
      positivity

lemma Packet.pure_bound {x k : ℕ} {S : Finset ℕ} (H : Packet x k 0 S) :
    (2:ℚ)/3 ≤ invAb S := by
  have lo (p) (hp : p ∈ tips S) : 8 ≤ 1+p := by
    obtain ⟨m,_,hm,eq⟩ := H.pure_leaf hp
    rw [eq]
    exact Nat.pow_le_pow_right (by decide : 0<2) hm
  have t := quarter_tail (tips S) 8 (by decide) lo (fun _ hp _ hq => H.tips_gap hp hq)
  norm_num at t
  linarith [H.endpoint_sum]

/-- The envelope has genuine gaps because the allowed exponents are odd. -/
theorem Packet.no_band {x k b : ℕ} {S : Finset ℕ} (H : Packet x k 0 S)
    (ob : Odd b) (ub : 1 - invAb S < (1:ℚ)/2^b) :
    1 - invAb S ≤ (2:ℚ)/3/2^b := by
  have lo (p) (hp : p ∈ tips S) : 2^(b+2) ≤ 1+p := by
    obtain ⟨m,om,_,eq⟩ := H.pure_leaf hp
    have hp' := (Finset.mem_filter.mp hp).1
    have r := H.invAb_le_factor hp'
    have id : 1 - ratio p = (1:ℚ)/2^m := by
      have h : (p:ℚ)+1 = 2^m := by exact_mod_cast (show p+1 = 2^m by omega)
      unfold ratio
      rw [← h]
      field_simp
      ring
    have lt : b < m := by
      by_contra! le
      have pw : (2:ℚ)^m ≤ 2^b := pow_le_pow_right₀ (by norm_num) le
      have ineq := div_le_div_of_nonneg_left (by norm_num : (0:ℚ) ≤ 1) (by positivity) pw
      linarith
    rw [eq]
    have := Nat.odd_iff.mp ob
    have := Nat.odd_iff.mp om
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have t := quarter_tail (tips S) (2^(b+2)) (by positivity) lo (fun _ hp _ hq => H.tips_gap hp hq)
  have eq : (8:ℚ)/(3*((2^(b+2):ℕ):ℚ)) = 2/3/2^b := by
    push_cast
    rw [pow_add]
    ring
  rw [eq] at t
  linarith [H.endpoint_sum]

#print axioms Packet.pure_bound
#print axioms Packet.no_band
end UnitaryCore

/-! A packet with no factor of three cannot fall into either of two
families of windows near a power of two. -/
namespace UnitaryCore
open Finset

theorem Packet.forbidden {x k b N : ℕ} {S : Finset ℕ} (H : Packet x k 0 S)
    (ob : Odd b) (bl : 3 ≤ b)
    (win : let F : ℚ := (x:ℚ)/2^N
           (1 < F ∧ F < 4/3) ∨ (2/3/2^b < 1-F ∧ 1-F < 1/2^b)) : False := by
  let F : ℚ := x / 2^N
  have eq : invAb S = (x:ℚ)/2^k := by simpa using H.invAb_eq
  have low : (2:ℚ)/3*2^k ≤ x := by
    have h := H.pure_bound
    rw [eq] at h
    exact (le_div_iff₀ (by positivity)).mp h
  have high : (x:ℚ) ≤ 2^k := by
    have h := H.invAb_le
    rw [eq,div_le_iff₀ (by positivity),one_mul] at h
    exact h
  have bounds : 1/2 < F ∧ F < 4/3 := by
    have h8 : (8 : ℚ) ≤ 2^b := by
      exact pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) bl
    have inv : (1:ℚ)/2^b ≤ 1/8 := by
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) h8
    have pp : (0:ℚ) < 2/3/2^b := by positivity
    rcases win with h|h
    · exact ⟨lt_trans (by norm_num) h.1,h.2⟩
    · dsimp [F]
      constructor <;> linarith [h.1,h.2]
  have same : k=N := by
    rcases lt_trichotomy k N with lt | eq' | gt
    · have pow : (2:ℚ)^(k+1) ≤ 2^N := pow_le_pow_right₀ (by norm_num) lt
      rw [pow_succ] at pow
      have u := (lt_div_iff₀ (by positivity : (0:ℚ)<2^N)).mp bounds.1
      linarith
    · exact eq'
    · have pow : (2:ℚ)^(N+1) ≤ 2^k := pow_le_pow_right₀ (by norm_num) gt
      rw [pow_succ] at pow
      have u := (div_lt_iff₀ (by positivity : (0:ℚ)<2^N)).mp bounds.2
      linarith
  rw [same] at eq
  rcases win with h|h
  · exact (not_lt.mpr H.invAb_le) (by rw [eq]; exact h.1)
  · have w := H.no_band ob (by rw [eq]; exact h.2)
    rw [eq] at w
    exact (not_lt.mpr w) h.1

lemma quotient_gap {u v w : ℚ} (hu : 8 ≤ u) (hv : 64 ≤ v)
    (eq : (1+u)*w = 1+u*v) :
    2/3/u < 1-w/v ∧ 1-w/v < 1/u := by
  have pu : 0 < u := by linarith
  have pv : 0 < v := by linarith
  have ne : 0 < 1+u := by linarith
  have h : 1-w/v = (v-1)/(v*(1+u)) := by
    field_simp
    linarith
  rw [h]
  constructor
  · field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hv)]
  · field_simp
    linarith

/-- Any quotient between nested binary exponents b and b*r, with b
odd and at least 3, must have a positive three-adic contribution. -/
theorem Packet.jump_cost {x k l b r : ℕ} {S : Finset ℕ} (H : Packet x k l S)
    (ob : Odd b) (bl : 3 ≤ b) (rl : 3 ≤ r)
    (eq : (1+2^b)*x = 1+2^(b*r)) : 1 ≤ l := by
  by_contra! hl
  obtain rfl : l=0 := by omega
  let N := b*r-b
  have bound := Nat.mul_le_mul_left b rl
  have big : 6 ≤ N := by dsimp [N]; omega
  have en : b*r=b+N := by dsimp [N]; omega
  rw [en,pow_add] at eq
  apply H.forbidden (N:=N) ob bl
  apply Or.inr
  apply quotient_gap
  · exact pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) bl
  · exact pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) big
  · exact_mod_cast eq

lemma Packet.source {x k j p : ℕ} {S : Finset ℕ} (H : Packet x k j S)
    (hp : p.Prime) (lp : 3 < p) (dp : p ∣ x) : p ∈ S := by
  have dd : p ∣ 2^k*3^j*(∏ r ∈ S, r) := by
    rw [← H.eqn]
    exact dvd_mul_of_dvd_left dp _
  have c2 : p.Coprime 2 := (Nat.coprime_primes hp (by decide)).mpr (by omega)
  have c3 : p.Coprime 3 := (Nat.coprime_primes hp (by decide)).mpr (by omega)
  have d := ((c2.pow_right k).mul_right (c3.pow_right j)).dvd_of_dvd_mul_left dd
  obtain ⟨r,hr,dv⟩ := (hp.prime.dvd_finsetProd_iff (fun n : ℕ => n)).mp d
  exact (Nat.prime_dvd_prime_iff_eq hp (H.prime r hr)).mp dv ▸ hr

lemma Packet.residue_one {x k p : ℕ} {S : Finset ℕ} (H : Packet x k 0 S)
    (hp : p ∈ S) : p%3=1 := by
  have pp := H.prime p hp
  have lp := H.big p hp
  have nd : ¬ 3 ∣ p := fun d =>
    (by omega : (3:ℕ) ≠ p) ((Nat.prime_dvd_prime_iff_eq (by decide) pp).mp d)
  have nn : ¬ 3 ∣ 1+p := fun d =>
    H.pure_no3 (dvd_mul_of_dvd_right (d.trans (Finset.dvd_prod_of_mem (fun n : ℕ => 1+n) hp)) _)
  omega

theorem Packet.squarefree_cost {x k l a : ℕ} {S : Finset ℕ} (H : Packet x k l S)
    (dx : x ∣ 1+2^a) (hx : x%4=3) : 1 ≤ l := by
  by_contra! hl
  obtain rfl : l=0 := by omega
  have n3 : ¬3 ∣ x := fun dv => H.pure_no3 (dvd_mul_of_dvd_left dv _)
  obtain ⟨p,pr,lp,dv,r⟩ := mod_four_factor hx n3
  have mem := H.source pr lp dv
  have r8 := binary_residue pr r (dv.trans dx)
  have r3 := H.residue_one mem
  obtain ⟨q,hq,dq,lq,eq⟩ := bad_factor (n := (1+p)/4)
    (Nat.odd_iff.mpr (by omega)) (by omega)
  have v := H.closed mem hq lq (dq.trans ⟨4,by omega⟩)
  have := H.residue_one v
  omega

theorem Packet.ternary_cost {k l e : ℕ} {S : Finset ℕ} (H : Packet (1+3^e) k l S)
    (he : 0 < e) (ev : Even e) : 1 ≤ l := by
  by_contra! hl
  obtain rfl : l=0 := by omega
  have h3 : 3 ∣ 3^e := dvd_pow_self 3 he.ne'
  have h4 : 3^e % 4 = 1 := by
    obtain ⟨i,hi⟩ := ev
    have h : (3:ℕ)^2 ≡ 1 [MOD 4] := by decide
    have h' := h.pow i
    rw [← pow_mul,two_mul,← hi,one_pow] at h'
    exact h'
  obtain ⟨p,pp,d,lp,res⟩ := bad_factor (n := (1+3^e)/2)
    (Nat.odd_iff.mpr (by omega)) (by omega)
  have hp := H.source pp lp (d.trans ⟨2,by omega⟩)
  have := H.residue_one hp
  omega

#print axioms Packet.jump_cost
#print axioms Packet.squarefree_cost
#print axioms Packet.ternary_cost
end UnitaryCore

/-!
# Cyclotomic windows for an odd binary exponent in Erdős 1052

For AaronChapman's H3 (#219757). The polynomial expansion, normalized
Möbius inversion, lower product estimate and geometric tail arguments
are adapted from remuonageru’s Cunningham order reduction (#97975)
Erdos1052.erdos_1052.R2.H2.R3.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1
(the file containing Erdos1052.FurtherTree.cyclotomic_ratio and
odd_cyclotomic_product, following #73163). Its discussion credits
itsrainingmani (#80713), CBaquero and futurum-dev (#65946) for the
allocation, threshold and forest arguments. Here the odd exponents
give a positive dyadic perturbation and a gap of 3b after b.
-/

namespace UnitaryCore
open Finset Polynomial ArithmeticFunction UniqueFactorizationMonoid
open scoped Classical ArithmeticFunction.Moebius

/-- The factor with index d in the odd-exponent binary seed. -/
noncomputable def binFactor (d : ℕ) : ℕ := ((cyclotomic (2*d) ℤ).eval 2).natAbs

lemma binFactor_pos (d : ℕ) : 0 < binFactor d :=
  Int.natAbs_pos.mpr (cyclotomic_pos' (2*d) (by decide : (1:ℤ) < 2)).ne'

/-- Evaluate Φ(2d)·Φ(d) at 2 for odd d and cancel ∏ Φ(d). -/
theorem factor_prod {a : ℕ} (ha : Odd a) :
    (∏ d ∈ a.divisors, binFactor d) = 1 + 2^a := by
  have pair (d : ℕ) (hd : d ∈ a.divisors) :
      (cyclotomic (2*d) ℤ).eval 2 * (cyclotomic d ℤ).eval 2 =
        (cyclotomic d ℤ).eval 4 := by
    have eq := congrArg (fun P : ℤ[X] => P.eval 2)
      (cyclotomic_expand_eq_cyclotomic_mul Nat.prime_two
        (ha.of_dvd_nat (Nat.mem_divisors.mp hd).1).not_two_dvd_nat ℤ)
    rw [expand_eval,eval_mul] at eq
    rw [Nat.mul_comm 2 d]
    exact eq.symm
  have poly (v : ℤ) : (∏ d ∈ a.divisors, (cyclotomic d ℤ).eval v) = v^a-1 := by
    simpa only [eval_prod,eval_sub,eval_pow,eval_X,eval_one] using
      congrArg (fun P : ℤ[X] => P.eval v) (prod_cyclotomic_eq_X_pow_sub_one ha.pos ℤ)
  have prod := prod_congr rfl pair
  rw [prod_mul_distrib,poly,poly] at prod
  have p2 : (2:ℤ) ≤ 2^a := by simpa using (pow_le_pow_right₀ (by norm_num : (1:ℤ) ≤ 2) ha.pos)
  have eq : (∏ d ∈ a.divisors, (cyclotomic (2*d) ℤ).eval 2) = 1+(2:ℤ)^a := by
    apply mul_right_cancel₀ (by omega : (2:ℤ)^a-1 ≠ 0)
    rw [prod,show (4:ℤ)^a = (2^a)^2 by rw [←pow_mul, mul_comm a 2, pow_mul]; norm_num]
    ring
  have natEq := congrArg Int.natAbsHom eq
  rw [map_prod] at natEq
  change (∏ d ∈ a.divisors, binFactor d) = (1+(2:ℤ)^a).natAbs at natEq
  simpa only [show 1+(2:ℤ)^a = ((1+2^a:ℕ):ℤ) by push_cast; rfl, Int.natAbs_natCast] using natEq

/-- Inversion restricted to the divisor-closed set of odd integers. -/
theorem binFactor_normalized {d : ℕ} (hd : Odd d) :
    (binFactor d : ℚ) / 2^d.totient =
      ∏ i ∈ d.divisors, (1 + (1/2:ℚ)^i)^μ (d/i) := by
  let f := fun n : ℕ => (binFactor n : ℚ)/2^n.totient
  let g := fun n : ℕ => 1+(1/2:ℚ)^n
  have fn (n : ℕ) (_ : 0<n) : f n ≠ 0 := by
    have := binFactor_pos n
    dsimp [f]
    positivity
  have gn (n : ℕ) (_ : 0<n) : g n ≠ 0 := by dsimp [g]; positivity
  have mul (n : ℕ) (_ : 0<n) (ho : Odd n) : (∏ i ∈ n.divisors, f i) = g n := by
    dsimp [f,g]
    rw [prod_div_distrib,prod_pow_eq_pow_sum,Nat.sum_totient,← Nat.cast_prod,factor_prod ho]
    push_cast
    rw [div_pow,one_pow]
    field_simp
    ring
  have inv := (prod_eq_iff_prod_pow_moebius_eq_on_of_nonzero {n : ℕ | Odd n}
    (fun _ _ dv odd => Odd.of_dvd_nat odd dv) fn gn).mp mul d hd.pos hd
  rw [Nat.prod_divisorsAntidiagonal' (fun x y => g y ^ μ x)] at inv
  exact inv.symm

/-- For odd d not squarefree, b = d / rad(d) is odd and at least 3.
Every nonzero Möbius exponent apart from the first is at an odd
multiple of b that is at least 3b. -/
lemma binFactor_sparse {d : ℕ} (hd : Odd d) (ns : ¬ Squarefree d) :
    let b := d / radical d
    Odd b ∧ 3 ≤ b ∧ b ∈ d.divisors ∧ μ (d/b) ≠ 0 ∧
    ∀ i ∈ d.divisors, μ (d/i) ≠ 0 → i ≠ b → 3*b ≤ i := by
  intro b
  have rd : radical d ∣ d := radical_dvd_self
  have bd : b ∣ d := Nat.div_dvd_of_dvd rd
  have bo := hd.of_dvd_nat bd
  have b1 : b ≠ 1 := by
    intro one
    have eq := Nat.mul_div_cancel' rd
    change radical d * b = d at eq
    rw [one,mul_one] at eq
    exact ns (eq ▸ (squarefree_radical : Squarefree (radical d)))
  refine ⟨bo, by have pos := bo.pos; have := Nat.odd_iff.mp bo; omega,
    Nat.mem_divisors.mpr ⟨bd,hd.pos.ne'⟩,?_,?_⟩
  · have eq : d/b = radical d := Nat.div_div_self rd hd.pos.ne'
    rw [eq]
    exact moebius_ne_zero_iff_squarefree.mpr squarefree_radical
  intro i hi nz ne
  have dv := (Nat.mem_divisors.mp hi).1
  have sq := moebius_ne_zero_iff_squarefree.mp nz
  have rd' := (dvd_radical_iff sq.isRadical hd.pos.ne').mpr (Nat.div_dvd_of_dvd dv)
  have div := Nat.div_dvd_div_left rd rd'
  rw [Nat.div_div_self dv hd.pos.ne'] at div
  obtain ⟨k,hk⟩ := div
  change i = b*k at hk
  have ko := (hd.of_dvd_nat dv).of_dvd_nat (show k ∣ i by rw [hk]; exact dvd_mul_left _ _)
  have k1 : k ≠ 1 := by intro one; rw [one,mul_one] at hk; contradiction
  have k3 : 3 ≤ k := by have := Nat.odd_iff.mp ko; omega
  rw [hk,mul_comm 3]
  exact Nat.mul_le_mul_left b k3

private theorem br_product_lower {T : Finset ℕ} (z : ℕ→ℚ) (low : ∀i∈T,0 ≤ z i) (high : ∀i∈T,z i ≤ 1) :
    1-∑i∈T,z i≤∏i∈T,(1-z i) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T no ih =>
    have L (x) (hx : x∈T) := low x (mem_insert_of_mem hx)
    have H (x) (hx : x∈T) := high x (mem_insert_of_mem hx)
    have li := low i (mem_insert_self ..)
    have hi := high i (mem_insert_self ..)
    have non := Finset.sum_nonneg L
    rw [Finset.sum_insert no,Finset.prod_insert no]
    have h := mul_le_mul_of_nonneg_left (ih L H) (sub_nonneg.mpr hi)
    nlinarith only [h,mul_nonneg li non]

private theorem br_half_tail (T : Finset ℕ) (b : ℕ) (lower : ∀i∈T,b ≤ i) :
    (∑i∈T,(1/2:ℚ)^i) ≤ 2*(1/2:ℚ)^b := by
  let M:=T.sup id+1
  have sub : T⊆Ico b M := fun i hi=>mem_Ico.mpr ⟨lower i hi,Nat.lt_succ_of_le (Finset.le_sup hi : id i ≤ T.sup id)⟩
  have sum := Finset.sum_le_sum_of_subset_of_nonneg sub (fun i _ _=>by positivity : ∀i∈Ico b M,i∉T → 0 ≤ (1/2:ℚ)^i)
  by_cases bm : b ≤ M
  · have exactSum := geom_sum_Ico (x:=(1/2:ℚ)) (by norm_num) bm
    rw [exactSum] at sum
    have : 0 ≤ (1/2:ℚ)^M := by positivity
    norm_num only [show (1/2:ℚ)-1= -(1/2) by norm_num,div_neg,div_div_eq_mul_div,div_one] at sum
    linarith
  · have empty : T=∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun i hi=>by have := mem_Ico.mp (sub hi);omega)
    simp [empty]

private lemma binFactor_zpow_lower (x : ℚ) (hx : 0 ≤ x) (k : ℤ)
    (hk : k = 0 ∨ k = 1 ∨ k = -1) :
    1 - x ≤ (1+x)^k := by
  rcases hk with e|e|e
  · rw [e,zpow_zero]
    linarith
  · rw [e,zpow_one]
    linarith
  · rw [e,zpow_neg_one,←one_div]
    exact (le_div_iff₀ (by linarith : 0 < 1+x)).mpr (by nlinarith [sq_nonneg x])

/-- The sum of 2⁻ⁱ from i=3b onwards is bounded by twice 2⁻³ᵇ.
Use the bound on the product and its reciprocal separately. -/
lemma binFactor_tail (A : Finset ℕ) (w : ℕ → ℤ) (b : ℕ)
    (hs : ∀ i ∈ A, 3*b ≤ i)
    (hw : ∀ i ∈ A, w i = 0 ∨ w i = 1 ∨ w i = -1) :
    let x := (1/2:ℚ)^b
    let P := ∏ i ∈ A, (1+(1/2:ℚ)^i)^(w i)
    1-2*x^3 ≤ P ∧ 1-2*x^3 ≤ P⁻¹ := by
  intro x P
  have hz (i : ℕ) (_ : i∈A) : 0 ≤ (1/2:ℚ)^i := by positivity
  have hu (i : ℕ) (_ : i∈A) : (1/2:ℚ)^i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have ht := br_half_tail A (3*b) hs
  rw [Nat.mul_comm 3 b,pow_mul] at ht
  have hl : 1-2*x^3 ≤ ∏ i ∈ A, (1-(1/2:ℚ)^i) :=
    (sub_le_sub_left ht _).trans (br_product_lower _ hz hu)
  constructor
  · apply hl.trans
    apply Finset.prod_le_prod (fun i h => sub_nonneg.mpr (hu i h))
    exact fun i h => binFactor_zpow_lower _ (hz i h) _ (hw i h)
  · apply hl.trans
    dsimp only [P]
    rw [← Finset.prod_inv_distrib]
    apply Finset.prod_le_prod (fun i h => sub_nonneg.mpr (hu i h))
    intro i hi
    rw [← zpow_neg]
    exact binFactor_zpow_lower _ (hz i hi) _ (by have := hw i hi; omega)

/-- The first sign dictates the side of 1 and leaves an explicit margin. -/
lemma binFactor_gap {x P : ℚ} (xp : 0 < x) (xs : x ≤ 1/8) (L : 1-2*x^3 ≤ P)
    (U : 1-2*x^3 ≤ P⁻¹) (w : ℤ) (hw : w = 1 ∨ w = -1) :
    let F := (1+x)^w * P
    (1 < F ∧ F < 4/3) ∨ ((2/3)*x < 1-F ∧ 1-F < x) := by
  have square : x^2 ≤ x/8 := by nlinarith only [mul_le_mul_of_nonneg_left xs xp.le]
  have cube : 2*x^3 < x^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left xs (sq_nonneg x), pow_pos xp 2]
  have g : 0 < 1-2*x^3 := by linarith
  have pp : 0 < P := g.trans_le L
  have ub : P < 1+x/4 := by
    have inv : (1-2*x^3)*P ≤ 1 := by
      rw [← le_div_iff₀ pp,one_div]; exact U
    apply lt_of_mul_lt_mul_left _ g.le
    have more : 1 < (1-x/8)*(1+x/4) := by nlinarith only [xp,square]
    exact inv.trans_lt (more.trans_le
      (mul_le_mul_of_nonneg_right (by linarith) (by linarith)))
  intro F
  rcases hw with hw|hw
  · left
    dsimp [F]
    rw [hw,zpow_one]
    constructor
    · exact lt_of_lt_of_le (show 1 < (1+x)*(1-x/8) by nlinarith only [xp,square])
        (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
    · exact lt_trans (mul_lt_mul_of_pos_left ub (by linarith))
        (by nlinarith only [xs,square])
  · right
    dsimp [F]
    rw [hw,zpow_neg_one,←div_eq_inv_mul]
    constructor
    · rw [lt_sub_comm]
      exact (div_lt_iff₀ (by linarith : 0 < 1+x)).mpr (by nlinarith only [ub,square])
    · rw [sub_lt_comm]
      exact (lt_div_iff₀ (by linarith : 0 < 1+x)).mpr (by nlinarith only [L,cube])

/-- For each odd non-squarefree d a normalized factor is either strictly
between 1 and 4/3, or just below 1 in an odd dyadic interval. -/
theorem factor_window {d : ℕ} (hd : Odd d) (ns : ¬ Squarefree d) :
    ∃ b N : ℕ, Odd b ∧ 3 ≤ b ∧
      let F : ℚ := (binFactor d : ℚ) / 2^N
      (1 < F ∧ F < 4/3) ∨ (2/3/2^b < 1-F ∧ 1-F < 1/2^b) := by
  let b := d / radical d
  let w := fun i : ℕ => μ (d/i)
  let A := (d.divisors.erase b).filter (fun i => w i ≠ 0)
  obtain ⟨bo,b3,mem,nz,sparse⟩ := binFactor_sparse hd ns
  have hs (i : ℕ) (hi : i ∈ A) : 3*b ≤ i := by
    obtain ⟨hi',ne⟩ := mem_filter.mp hi
    obtain ⟨diff,dv⟩ := mem_erase.mp hi'
    exact sparse i dv ne diff
  have hw (i : ℕ) (_ : i ∈ A) : w i = 0 ∨ w i = 1 ∨ w i = -1 := by
    rcases moebius_eq_or (d/i) with h|h|h <;> dsimp [w] <;> omega
  have first : w b = 1 ∨ w b = -1 := by
    have n : w b ≠ 0 := nz
    rcases moebius_eq_or (d/b) with h|h|h <;> dsimp [w] at * <;> omega
  obtain ⟨L,U⟩ := binFactor_tail A w b hs hw
  have small : (1/2:ℚ)^b ≤ 1/8 :=
    (pow_le_pow_of_le_one (by norm_num : (0:ℚ)≤1/2) (by norm_num : (1/2:ℚ)≤1) b3).trans (by norm_num)
  have claim := binFactor_gap (by positivity) small L U (w b) first
  refine ⟨b,d.totient,bo,b3,?_⟩
  dsimp only
  rw [binFactor_normalized hd,← Finset.mul_prod_erase _ _ mem]
  have eq : (∏ i ∈ A, (1+(1/2:ℚ)^i)^(w i)) =
      (∏ i ∈ d.divisors.erase b, (1+(1/2:ℚ)^i)^(w i)) := by
    apply Finset.prod_subset (Finset.filter_subset _ _)
    intro i hi out
    have z : w i = 0 := by
      by_contra ne
      exact out (mem_filter.mpr ⟨hi,ne⟩)
    rw [z,zpow_zero]
  rw [eq] at claim
  rw [show (2/3:ℚ)/2^b = (2/3:ℚ)*(1/2)^b by rw [div_pow,one_pow]; ring,
      show (1:ℚ)/2^b = (1/2:ℚ)^b by rw [div_pow,one_pow]]
  exact claim

#print axioms factor_prod
#print axioms binFactor_normalized
#print axioms factor_window

end UnitaryCore

/-! Exact three-adic costs for squarefree indices, powers of 3, and
chains of prime multiplications. The factor product is proved above. -/
namespace UnitaryCore
open Finset

lemma seed_four {a : ℕ} (ha : 1 < a) : (1+2^a)%4=1 := by
  have : 4 ∣ 2^a := pow_dvd_pow (2:ℕ) (show 2≤a by omega)
  omega

theorem factor_four {d : ℕ} (hd : Odd d) (sf : Squarefree d) :
    binFactor d % 4 = 3 := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    have all := factor_prod hd
    by_cases eq : d=1
    · subst d
      simpa using congrArg (fun z : ℕ => z%4) all
    have big := hd.pos
    have ne : 1 < d := by omega
    have mem := Nat.mem_divisors_self d hd.pos.ne'
    let T := d.divisors.erase d
    have pre : (∏ x ∈ T, binFactor x) ≡ (∏ _x ∈ T, (3:ℕ)) [MOD 4] := by
      apply Nat.ModEq.prod
      intro k hk
      obtain ⟨nk,dk⟩ := mem_erase.mp hk
      have kd := Nat.dvd_of_mem_divisors dk
      exact ih k (lt_of_le_of_ne (Nat.le_of_dvd hd.pos kd) nk) (hd.of_dvd_nat kd)
        (sf.squarefree_of_dvd kd)
    have even : 2 ∣ d.divisors.card := by
      rw [num_divisors sf]
      exact dvd_pow_self _ (Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr ne)).ne'
    have ct : T.card = d.divisors.card-1 := Finset.card_erase_of_mem mem
    have pos := Finset.card_pos.mpr ⟨d,mem⟩
    have ot : Odd T.card := Nat.odd_iff.mpr (by omega)
    have pt : (3:ℕ)^T.card ≡ 3 [MOD 4] := by
      obtain ⟨k,ek⟩ := ot
      rw [ek,pow_succ,pow_mul]
      have h : (3:ℕ)^2 ≡ 1 [MOD 4] := by decide
      simpa using (h.pow k).mul_right 3
    rw [Finset.prod_const] at pre
    have ma := (pre.trans pt).mul_left (binFactor d)
    rw [show binFactor d * (∏ x ∈ T, binFactor x) = 1+2^d from
      (Finset.mul_prod_erase _ _ mem).trans all] at ma
    change (1+2^d)%4 = binFactor d*3%4 at ma
    have := seed_four ne
    omega

lemma factor_dvd {a d : ℕ} (ha : Odd a) (h : d ∣ a) : binFactor d ∣ 1+2^a := by
  rw [← factor_prod ha]
  exact Finset.dvd_prod_of_mem binFactor (Nat.mem_divisors.mpr ⟨h,ha.pos.ne'⟩)

theorem three_factor_rel (t : ℕ) :
    (1+2^(3^t))*binFactor (3^(t+1)) = 1+2^(3^(t+1)) := by
  have h := factor_prod ((by decide : Odd (3:ℕ)).pow (n := t))
  have h' := factor_prod ((by decide : Odd (3:ℕ)).pow (n := t+1))
  rw [Nat.prod_divisors_prime_pow Nat.prime_three] at h h'
  rw [Finset.prod_range_succ, h] at h'
  exact h'

lemma Packet.source3 {x k j : ℕ} {S : Finset ℕ} (H : Packet x k j S) (d : 3 ∣ x) :
    1 ≤ j := by
  by_contra! lj
  obtain rfl : j=0 := by omega
  exact H.pure_no3 (dvd_mul_of_dvd_left d _)

theorem Packet.three_index_cost {t k j : ℕ} {S : Finset ℕ}
    (H : Packet (binFactor (3^(t+1))) k j S) (ht : 1 ≤ t) :
    2 ≤ j := by
  let n := 3^t
  have hn : 3 ≤ n := Nat.pow_le_pow_right (by decide : 0 < (3:ℕ)) ht
  have on' : Odd n := (by decide : Odd (3:ℕ)).pow
  let x := binFactor (3^(t+1))
  have h : (1+2^n)*x = 1+2^(n*3) := by
    simpa only [n,x,pow_succ] using three_factor_rel t
  have xr : x%3 = 0 := by
    have three : 3 ∣ 1+2^n := by simpa using nested_seed on' (one_dvd n)
    obtain ⟨m,hm,res⟩ := odd_quotient (x := 2^n) (by omega) (by decide : Odd (3:ℕ))
    rw [pow_mul,hm] at h
    have eq := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 1+2^n) h
    rw [eq,res]
  have x4 : x%4 = 1 := by
    have nn := seed_four (show 1<n by omega)
    have n3 := seed_four (show 1<n*3 by omega)
    have hmod := congrArg (fun z : ℕ => z%4) h
    rw [Nat.mul_mod,nn,n3,one_mul,Nat.mod_mod] at hmod
    exact hmod
  obtain ⟨c,hc⟩ := Nat.dvd_of_mod_eq_zero xr
  have cost := H.source3 (show 3 ∣ binFactor (3^(t+1)) from ⟨c,hc⟩)
  by_contra! low
  obtain rfl : j=1 := by omega
  have lower : Packet c k 0 S := by
    refine ⟨H.prime,H.big,?_⟩
    have he : x * (∏ p ∈ S, (1+p)) = 2^k*3^1*(∏ p ∈ S, p) := H.eqn
    rw [hc] at he
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < (3:ℕ))
    convert he using 1 <;> ring
  have dc : c ∣ 1+2^(3^(t+1)) :=
    (show c ∣ x from ⟨3,by rw [hc,mul_comm]⟩).trans
      (factor_dvd ((by decide : Odd (3:ℕ)).pow (n := t+1)) dvd_rfl)
  have no := lower.squarefree_cost dc (by omega)
  omega

theorem Packet.cost_sum {F w : ℕ → ℕ} {D : Finset ℕ} {k j : ℕ} {S : Finset ℕ}
    (H : Packet (∏ d ∈ D, F d) k j S)
    (one : ∀ d ∈ D, ∀ {T : Finset ℕ} {u v : ℕ}, Packet (F d) u v T → w d ≤ v) :
    ∑ d ∈ D, w d ≤ j := by
  classical
  induction D using Finset.induction_on generalizing S k j with
  | empty => simp
  | @insert x D hx ih =>
    rw [Finset.prod_insert hx] at H
    obtain ⟨T,U,_,_,_,_,i,l,_,le,first,rest⟩ := H.split
    have a := one x (mem_insert_self ..) first
    have b := ih rest (fun d hd => one d (mem_insert_of_mem hd))
    rw [Finset.sum_insert hx]
    omega

#print axioms factor_four
#print axioms Packet.three_index_cost
#print axioms Packet.cost_sum
end UnitaryCore

/-! A three-adic charge for every divisor of the binary exponent. -/
namespace UnitaryCore
open Finset

theorem Packet.factor_cost {a d k j : ℕ} {S : Finset ℕ}
    (H : Packet (binFactor d) k j S) (ha : Odd a) (da : d ∣ a) : 1 ≤ j := by
  have hd := ha.of_dvd_nat da
  by_cases sq : Squarefree d
  · exact H.squarefree_cost (factor_dvd ha da) (factor_four hd sq)
  obtain ⟨b,N,hb,bl,win⟩ := factor_window hd sq
  by_contra! lo
  obtain rfl : j = 0 := by omega
  exact H.forbidden (N := N) hb bl win

/-- All odd indices, including arbitrary powers of primes congruent to 1 mod 3.
No squarefreeness assumptions on the seeds are needed. -/
theorem Forest.divisor_bound {e a : ℕ} {S : Finset ℕ} (H : Forest e a S)
    (he : 0 < e) (ev : Even e) (ha : Odd a) :
    a.divisors.card + (padicValNat 3 a - 1) + 1 ≤ e := by
  let P := (Finset.Icc 2 (padicValNat 3 a)).image (fun t => (3:ℕ)^t)
  have sz : P.card = padicValNat 3 a - 1 := by
    unfold P
    rw [card_image_of_injective _
      (pow_right_strictMono₀ (by decide : 1 < (3:ℕ))).injective, Nat.card_Icc]
    omega
  have sub : P ⊆ a.divisors := by
    intro d hd
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hd
    exact Nat.mem_divisors.mpr ⟨(padicValNat_dvd_iff_le ha.pos.ne').mpr
      (mem_Icc.mp ht).2, ha.pos.ne'⟩
  let w := fun d => 1 + if d ∈ P then 1 else 0
  have tally : ∑ d ∈ a.divisors, w d = a.divisors.card + (padicValNat 3 a - 1) := by
    simp only [w,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,sum_boole,
      filter_mem_eq_inter, inter_eq_right.mpr sub,sz,Nat.cast_id]
  obtain ⟨T,U,_,_,_,_,i,l,_,le,hb,ht⟩ := H.whole.split
  have ter := ht.ternary_cost he ev
  rw [← factor_prod ha] at hb
  have bound : ∑ d ∈ a.divisors, w d ≤ l := by
    apply hb.cost_sum
    intro d hd A k j C
    dsimp only [w]
    split_ifs with pin
    · obtain ⟨t,tm,rfl⟩ := mem_image.mp pin
      have tm' := (mem_Icc.mp tm).1
      obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show t ≠ 0 by omega)
      exact C.three_index_cost (by omega)
    · simpa using C.factor_cost ha (Nat.dvd_of_mem_divisors hd)
  omega

#print axioms Packet.factor_cost
#print axioms Forest.divisor_bound
end UnitaryCore

/-! Quantitative separation between packet abundances and one.
If the 3-cost is small, the gap between powers of 2 and 3
creates a *uniform* cost in the product of the local abundances. -/
namespace UnitaryCore
open Finset

def abundance (x k j : ℕ) : ℚ := 2^k * 3^j / x

theorem Packet.abundance_one {x k j : ℕ} {S : Finset ℕ} (H : Packet x k j S) :
    1 ≤ abundance x k j := by
  have h := H.invAb_le
  rw [H.invAb_eq,div_le_iff₀ (by positivity),one_mul] at h
  have := H.positive
  exact (one_le_div (by positivity)).mpr h

/-- A finite-range separation test. The value of δ is a free parameter. -/
def PhaseGap (D : ℕ) (δ : ℚ) : Prop :=
  ∀ j : ℕ, 0 < j → j < D → ∀ m : ℕ,
    (1+4*δ)*2^m ≤ 3^j ∨ (1+4*δ)*3^j ≤ 2^m

lemma PhaseGap.shift {D j : ℕ} {δ : ℚ} (g : PhaseGap D δ)
    (small : δ ≤ 1/4) (jp : 0 < j) (lo : j < D) ( k N : ℕ) :
    (1+4*δ)*2^N ≤ 2^k*3^j ∨ (1+4*δ)*(2^k*3^j) ≤ 2^N := by
  by_cases h : k ≤ N
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [pow_add]
    rcases g j jp lo m with l|r
    · left
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left l (by positivity)
    · right
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left r (by positivity)
  · left
    have t : (2:ℚ)^(N+1) ≤ 2^k := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [pow_succ] at t
    have u : (2:ℚ)^k ≤ 2^k * 3^j := le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ (by norm_num))
    exact le_trans (mul_le_mul_of_nonneg_right (by linarith : 1+4*δ ≤ 2) (by positivity))
      (by rw [mul_comm]; exact t.trans u)

theorem phase_margin {x y z δ : ℚ} (pz : 0 < z) (py : 0 < y)
    (px : 0 < x) (dp : 0 < δ) (small : δ ≤ 1/4) (hi : x ≤ y)
    (low : 1-δ < x/z) (up : x/z < 1+δ)
    (gap : (1+4*δ)*z ≤ y ∨ (1+4*δ)*y ≤ z) :
    1+δ ≤ y/x := by
  rcases gap with a|a
  · have ux := (div_lt_iff₀ pz).mp up
    rw [le_div_iff₀ px]
    refine le_trans (mul_le_mul_of_nonneg_left ux.le (by linarith)) ?_
    rw [← mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_right
      (by nlinarith : (1+δ)*(1+δ) ≤ 1+4*δ) pz.le) a
  · exfalso
    have lx := (lt_div_iff₀ pz).mp low
    have zn := mul_le_mul_of_nonneg_left a (by linarith : 0 ≤ 1-δ)
    rw [← mul_assoc] at zn
    have big := mul_le_mul_of_nonneg_right
      (by nlinarith : 1 ≤ (1-δ)*(1+4*δ)) py.le
    linarith

theorem Packet.block_charge {x k D j N : ℕ} {S : Finset ℕ} {δ : ℚ}
    (H : Packet x k j S) (g : PhaseGap D δ) (dp : 0 < δ) (small : δ ≤ 1/4)
    (jp : 0 < j) (near : 1-δ < (x:ℚ)/2^N ∧ (x:ℚ)/2^N < 1+δ) :
    δ*D ≤ δ*j + D*(abundance x k j - 1) := by
  by_cases l : j < D
  · have := H.positive
    have bound : 1+δ ≤ abundance x k j := by
      have hi := (one_le_div (by positivity : 0 < (x:ℚ))).mp H.abundance_one
      exact phase_margin (by positivity) (by positivity) (by positivity)
        dp small hi near.1 near.2 (g.shift small jp l k N)
    have t := mul_le_mul_of_nonneg_left
      (by linarith : δ ≤ abundance x k j - 1) (by positivity : (0:ℚ) ≤ D)
    linarith [show 0 ≤ δ*j by positivity]
  · have t : (D:ℚ) ≤ j := by exact_mod_cast le_of_not_gt l
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left t dp.le)
      (mul_nonneg (by positivity) (sub_nonneg.mpr H.abundance_one))

theorem Packet.abundance_mul {x y k j i l : ℕ} {S T : Finset ℕ}
    (A : Packet x i l S) (B : Packet y (k-i) (j-l) T) (ik : i ≤ k) (lj : l ≤ j) :
    (abundance x i l - 1) + (abundance y (k-i) (j-l) - 1) ≤ abundance (x*y) k j - 1 := by
  have eq : abundance (x*y) k j = abundance x i l * abundance y (k-i) (j-l) := by
    simp only [abundance,Nat.cast_mul,div_mul_div_comm]
    rw [mul_mul_mul_comm ((2:ℚ)^i), ← pow_add, ← pow_add, Nat.add_sub_of_le ik,
      Nat.add_sub_of_le lj]
  rw [eq]
  nlinarith [A.abundance_one,B.abundance_one]

theorem Packet.sum_charge {F : ℕ → ℕ} {E : Finset ℕ} {k j D : ℕ}
    {S : Finset ℕ} {δ : ℚ} (H : Packet (∏ d ∈ E, F d) k j S)
    (dp : 0 < δ)
    (one : ∀ d ∈ E, ∀ {T : Finset ℕ} {u v : ℕ}, Packet (F d) u v T →
      δ*D ≤ δ*v + D*(abundance (F d) u v - 1)) :
    δ*D*E.card ≤ δ*j + D*(abundance (∏ d ∈ E, F d) k j - 1) := by
  classical
  induction E using Finset.induction_on generalizing S k j with
  | empty =>
    rw [card_empty,Nat.cast_zero,mul_zero]
    exact add_nonneg (by positivity) (mul_nonneg (by positivity) (sub_nonneg.mpr H.abundance_one))
  | @insert d E hd ih =>
    rw [Finset.prod_insert hd] at H ⊢
    obtain ⟨T,U,_,_,_,_,i,l,ik,lj,A,B⟩ := H.split
    have ax := one d (mem_insert_self ..) A
    have rest := ih B (fun c hc => one c (mem_insert_of_mem hc))
    rw [Nat.cast_sub lj] at rest
    have combine := mul_le_mul_of_nonneg_left (A.abundance_mul B ik lj)
      (by positivity : (0:ℚ) ≤ D)
    rw [card_insert_of_notMem hd,Nat.cast_add,Nat.cast_one]
    linarith only [combine,ax,rest]

#print axioms Packet.block_charge
#print axioms Packet.sum_charge
end UnitaryCore

/-!
# Cyclotomic factors in base 2ˢ for Erdős 1052

For AaronChapman's H3 (#219757). Adapted from the binary case in
`Cyclo`, following remuonageru’s Cunningham order reduction (#97975),
Erdos1052.erdos_1052.R2.H2.R3.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1
(the file containing Erdos1052.FurtherTree.cyclotomic_ratio and
odd_cyclotomic_product, following #73163). Its discussion credits
itsrainingmani (#80713), CBaquero and futurum-dev (#65946) for the
allocation, threshold and forest arguments.

Taking odd s ≥ 3 puts even the squarefree indices in the range of the
binary tail estimate. Each normalized factor is within 2/2ˢ of one.
-/

namespace UnitaryCore
open Finset Polynomial ArithmeticFunction UniqueFactorizationMonoid
open scoped Classical ArithmeticFunction.Moebius

/-- The factor Φ₂ᵈ(2ˢ) in a block with odd exponent s. -/
noncomputable def blockFactor (s d : ℕ) : ℕ :=
  ((cyclotomic (2*d) ℤ).eval (2^s)).natAbs

lemma blockFactor_pos {s : ℕ} (hs : Odd s) (d : ℕ) : 0 < blockFactor s d :=
  Int.natAbs_pos.mpr (cyclotomic_pos' (2*d)
    (one_lt_pow₀ (by norm_num : (1:ℤ) < 2) hs.pos.ne')).ne'

/-- Cancel the product of Φᵈ(2ˢ) over divisors of a. -/
theorem block_prod {s a : ℕ} (hs : Odd s) (ha : Odd a) :
    (∏ d ∈ a.divisors, blockFactor s d) = 1 + 2^(s*a) := by
  have pair (d : ℕ) (hd : d ∈ a.divisors) :
      (cyclotomic (2*d) ℤ).eval (2^s) * (cyclotomic d ℤ).eval (2^s) =
        (cyclotomic d ℤ).eval ((2^s)^2) := by
    have eq := congrArg (fun P : ℤ[X] => P.eval (2^s))
      (cyclotomic_expand_eq_cyclotomic_mul Nat.prime_two
        (ha.of_dvd_nat (Nat.mem_divisors.mp hd).1).not_two_dvd_nat ℤ)
    rw [expand_eval,eval_mul] at eq
    rw [Nat.mul_comm 2 d]
    exact eq.symm
  have poly (v : ℤ) : (∏ d ∈ a.divisors, (cyclotomic d ℤ).eval v) = v^a-1 := by
    simpa only [eval_prod,eval_sub,eval_pow,eval_X,eval_one] using
      congrArg (fun P : ℤ[X] => P.eval v) (prod_cyclotomic_eq_X_pow_sub_one ha.pos ℤ)
  have prod := prod_congr rfl pair
  rw [prod_mul_distrib,poly,poly,←pow_mul,←pow_mul,←pow_mul,
      mul_comm 2 a, ←mul_assoc s a 2, pow_mul _ (s*a)] at prod
  have p2 : (1:ℤ) < 2^(s*a) :=
    one_lt_pow₀ (by norm_num) (Nat.mul_pos hs.pos ha.pos).ne'
  have eq : (∏ d ∈ a.divisors, (cyclotomic (2*d) ℤ).eval (2^s)) = 1+(2:ℤ)^(s*a) := by
    apply mul_right_cancel₀ (by omega : (2:ℤ)^(s*a)-1 ≠ 0)
    rw [prod]
    ring
  have natEq := congrArg Int.natAbsHom eq
  rw [map_prod] at natEq
  change (∏ d ∈ a.divisors, blockFactor s d) = (1+(2:ℤ)^(s*a)).natAbs at natEq
  simpa only [show 1+(2:ℤ)^(s*a) = ((1+2^(s*a):ℕ):ℤ) by push_cast; rfl,
    Int.natAbs_natCast] using natEq

/-- Möbius inversion with exponents scaled by s. -/
theorem blockFactor_normalized {s d : ℕ} (hs : Odd s) (hd : Odd d) :
    (blockFactor s d : ℚ) / 2^(s*d.totient) =
      ∏ i ∈ d.divisors, (1 + (1/2:ℚ)^(s*i))^μ (d/i) := by
  let f := fun n : ℕ => (blockFactor s n : ℚ)/(2^s)^n.totient
  let g := fun n : ℕ => 1+(1/2:ℚ)^(s*n)
  have fn (n : ℕ) (_ : 0<n) : f n ≠ 0 := by
    have := blockFactor_pos hs n
    dsimp [f]
    positivity
  have gn (n : ℕ) (_ : 0<n) : g n ≠ 0 := by dsimp [g]; positivity
  have mul (n : ℕ) (_ : 0<n) (ho : Odd n) : (∏ i ∈ n.divisors, f i) = g n := by
    dsimp [f,g]
    rw [prod_div_distrib,prod_pow_eq_pow_sum,Nat.sum_totient,← Nat.cast_prod,
        block_prod hs ho,←pow_mul]
    push_cast
    rw [div_pow,one_pow]
    field_simp
    ring
  have inv := (prod_eq_iff_prod_pow_moebius_eq_on_of_nonzero {n : ℕ | Odd n}
    (fun _ _ dv odd => Odd.of_dvd_nat odd dv) fn gn).mp mul d hd.pos hd
  rw [Nat.prod_divisorsAntidiagonal' (fun x y => g y ^ μ x)] at inv
  rw [pow_mul 2]
  exact inv.symm

/-- The first nontrivial Möbius term has odd index t. All later terms
have index at least 3t. For squarefree d the first index is one. -/
lemma blockFactor_sparse {d : ℕ} (hd : Odd d) :
    ∃ t : ℕ, Odd t ∧ t ∈ d.divisors ∧ μ (d/t) ≠ 0 ∧
    ∀ i ∈ d.divisors, μ (d/i) ≠ 0 → i ≠ t → 3*t ≤ i := by
  by_cases sq : Squarefree d
  · refine ⟨1, odd_one, Nat.mem_divisors.mpr ⟨one_dvd d,hd.pos.ne'⟩, ?_, ?_⟩
    · rw [Nat.div_one]
      exact moebius_ne_zero_iff_squarefree.mpr sq
    · intro i hi _ ne
      have := Nat.odd_iff.mp (hd.of_dvd_nat (Nat.mem_divisors.mp hi).1)
      omega
  · obtain ⟨odd, _, mem, nz, sparse⟩ := binFactor_sparse hd sq
    exact ⟨_, odd, mem, nz, sparse⟩

/-- Apply the binary tail estimate to the image of A under i ↦ si. -/
lemma blockFactor_tail {s : ℕ} (hs : Odd s) (A : Finset ℕ) (w : ℕ → ℤ) (t : ℕ)
    (ht : ∀ i ∈ A, 3*t ≤ i)
    (hw : ∀ i ∈ A, w i = 0 ∨ w i = 1 ∨ w i = -1) :
    let x := (1/2:ℚ)^(s*t)
    let P := ∏ i ∈ A, (1+(1/2:ℚ)^(s*i))^(w i)
    1-2*x^3 ≤ P ∧ 1-2*x^3 ≤ P⁻¹ := by
  let B := A.image (fun i => s*i)
  have bound (j : ℕ) (hj : j ∈ B) : 3*(s*t) ≤ j := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left s (ht i hi)
  let v := fun j => w (j/s)
  have weight (j : ℕ) (hj : j ∈ B) : v j = 0 ∨ v j = 1 ∨ v j = -1 := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    simpa only [v, Nat.mul_div_cancel_left _ hs.pos] using hw i hi
  have eq : (∏ j ∈ B, (1+(1/2:ℚ)^j)^(v j)) =
      (∏ i ∈ A, (1+(1/2:ℚ)^(s*i))^(w i)) := by
    unfold B
    rw [Finset.prod_image (fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_left hs.pos e)]
    simp only [v, Nat.mul_div_cancel_left _ hs.pos]
  simpa only [eq] using binFactor_tail B v (s*t) bound weight

/-- Both signs of the leading term keep the product within 2x of one. -/
lemma blockFactor_close {x P : ℚ} (xp : 0 < x) (xs : x ≤ 1/8) (L : 1-2*x^3 ≤ P)
    (U : 1-2*x^3 ≤ P⁻¹) (w : ℤ) (hw : w = 1 ∨ w = -1) :
    let F := (1+x)^w * P
    1-2*x < F ∧ F < 1+2*x := by
  have square : x^2 ≤ x/8 := by nlinarith only [mul_le_mul_of_nonneg_left xs xp.le]
  have cube : 2*x^3 < x^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left xs (sq_nonneg x), pow_pos xp 2]
  have g : 0 < 1-2*x^3 := by linarith
  have pp : 0 < P := g.trans_le L
  have ub : P < 1+x/4 := by
    have inv : (1-2*x^3)*P ≤ 1 := by
      rw [← le_div_iff₀ pp,one_div]; exact U
    apply lt_of_mul_lt_mul_left _ g.le
    have more : 1 < (1-x/8)*(1+x/4) := by nlinarith only [xp,square]
    exact inv.trans_lt (more.trans_le
      (mul_le_mul_of_nonneg_right (by linarith) (by linarith)))
  constructor
  · rcases binFactor_gap xp xs L U w hw with ⟨lo,_⟩ | ⟨_,lo⟩ <;> linarith
  · rcases hw with hw|hw
    · rw [hw,zpow_one]
      exact lt_trans (mul_lt_mul_of_pos_left ub (by linarith))
        (by nlinarith only [xp,square])
    · rw [hw,zpow_neg_one,←div_eq_inv_mul]
      exact (div_lt_iff₀ (by linarith : 0 < 1+x)).mpr (by nlinarith only [xp,ub,sq_nonneg x])

/-- For every odd d the normalized factor satisfies the binary window
dichotomy with first exponent b ≥ s, as well as a uniform error bound. -/
theorem block_near {s d : ℕ} (hs : Odd s) (s3 : 3 ≤ s) (hd : Odd d) :
    ∃ b N : ℕ, Odd b ∧ s ≤ b ∧
      let F : ℚ := (blockFactor s d : ℚ) / 2^N
      ((1 < F ∧ F < 4/3) ∨ (2/3/2^b < 1-F ∧ 1-F < 1/2^b)) ∧
      (1 - 2/2^s < F ∧ F < 1 + 2/2^s) := by
  obtain ⟨t,ot,mem,nz,sparse⟩ := blockFactor_sparse hd
  let w := fun i : ℕ => μ (d/i)
  let A := (d.divisors.erase t).filter (fun i => w i ≠ 0)
  have ht (i : ℕ) (hi : i ∈ A) : 3*t ≤ i := by
    obtain ⟨hi',ne⟩ := mem_filter.mp hi
    obtain ⟨diff,dv⟩ := mem_erase.mp hi'
    exact sparse i dv ne diff
  have hw (i : ℕ) (_ : i ∈ A) : w i = 0 ∨ w i = 1 ∨ w i = -1 := by
    rcases moebius_eq_or (d/i) with h|h|h <;> dsimp [w] <;> omega
  have first : w t = 1 ∨ w t = -1 := by
    dsimp [w]
    rcases moebius_eq_or (d/t) with h|h|h <;> omega
  obtain ⟨L,U⟩ := blockFactor_tail hs A w t ht hw
  have sb := Nat.le_mul_of_pos_right s ot.pos
  have mono := pow_le_pow_of_le_one (by norm_num : (0:ℚ) ≤ 1/2)
    (by norm_num : (1/2:ℚ) ≤ 1) sb
  have small : (1/2:ℚ)^(s*t) ≤ 1/8 :=
    mono.trans ((pow_le_pow_of_le_one (by norm_num) (by norm_num) s3).trans (by norm_num))
  have gap := binFactor_gap (by positivity) small L U (w t) first
  have close := blockFactor_close (by positivity) small L U (w t) first
  have eq : (∏ i ∈ A, (1+(1/2:ℚ)^(s*i))^(w i)) =
      (∏ i ∈ d.divisors.erase t, (1+(1/2:ℚ)^(s*i))^(w i)) := by
    apply Finset.prod_subset (Finset.filter_subset _ _)
    intro i hi out
    have z : w i = 0 := by
      by_contra ne
      exact out (mem_filter.mpr ⟨hi,ne⟩)
    rw [z,zpow_zero]
  rw [eq] at gap close
  refine ⟨s*t,s*d.totient,hs.mul ot,sb,?_⟩
  dsimp only
  rw [blockFactor_normalized hs hd,← Finset.mul_prod_erase _ _ mem]
  constructor
  · rw [show (2/3:ℚ)/2^(s*t) = (2/3:ℚ)*(1/2)^(s*t) by rw [div_pow,one_pow]; ring,
        show (1:ℚ)/2^(s*t) = (1/2:ℚ)^(s*t) by rw [div_pow,one_pow]]
    exact gap
  · have err : 2*(1/2:ℚ)^(s*t) ≤ 2/2^s := by
      rw [show (2:ℚ)/2^s = 2*(1/2)^s by rw [div_pow,one_pow]; ring]
      exact mul_le_mul_of_nonneg_left mono (by norm_num)
    exact ⟨(sub_le_sub_left err 1).trans_lt close.1, close.2.trans_le (add_le_add_right err 1)⟩

#print axioms block_prod
#print axioms block_near

end UnitaryCore

/-! Each block has either high cost in powers of three or it consumes
a definite proportion of the available abundance. This applies to all
divisors in the shifted factorization, including squarefree ones. -/
namespace UnitaryCore
open Finset

lemma crude_phase_gap (D : ℕ) : PhaseGap D (1/(4*3^D)) := by
  intro j jp lt m
  have neq : (3:ℕ)^j ≠ 2^m := by
    intro eq
    have h : 3 ∣ (2:ℕ)^m := eq ▸ dvd_pow_self 3 jp.ne'
    exact (by decide : ¬ (3:ℕ) ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)
  have sm : (3:ℚ)^j ≤ 3^D := pow_le_pow_right₀ (by norm_num) lt.le
  have step {x y : ℚ} (small : x ≤ 3^D) (gap : x+1 ≤ y) :
      (1+4*(1/(4*3^D)))*x ≤ y := by
    have h : (1+4*(1/(4*3^D)))*x = x + x/3^D := by field_simp
    rw [h]
    exact le_trans (add_le_add_right ((div_le_one (by positivity)).mpr small) _) gap
  rcases lt_or_gt_of_ne neq with l|g
  · right
    exact step sm (by exact_mod_cast Nat.succ_le_of_lt l)
  · left
    have inc : (2:ℚ)^m + 1 ≤ 3^j := by exact_mod_cast Nat.succ_le_of_lt g
    exact step (by linarith) inc

lemma Forest.abundance_lt {a e : ℕ} {S : Finset ℕ} (_H : Forest e a S) :
    abundance ((1+2^a)*(1+3^e)) (a+1) e < 2 := by
  rw [abundance,div_lt_iff₀ (by positivity)]
  push_cast
  rw [pow_succ]
  nlinarith [show 0 < (2:ℚ)^a by positivity, show 0 < (3:ℚ)^e by positivity]

theorem Forest.block_bound {s m e D : ℕ} {S : Finset ℕ} {δ : ℚ}
    (H : Forest e (s*m) S) (ha : Odd (s*m))
    (g : PhaseGap D δ) (dp : 0 < δ) (small : δ ≤ 1/4)
    (s3 : 3 ≤ s) (sep : 2/2^s ≤ δ) :
    δ*D*m.divisors.card ≤ δ*e + D := by
  have hs := ha.of_dvd_nat (dvd_mul_right s m)
  have hm := ha.of_dvd_nat (dvd_mul_left m s)
  obtain ⟨T,U,_,_,_,_,i,l,ik,lj,A,B⟩ := H.whole.split
  have mx := A.abundance_mul B ik lj
  have less : abundance (1+2^(s*m)) i l - 1 ≤ 1 := by
    linarith only [mx,B.abundance_one,H.abundance_lt]
  rw [← block_prod hs hm] at A less
  have ch : δ*D*m.divisors.card ≤ δ*l + D*(abundance
      (∏ d ∈ m.divisors, blockFactor s d) i l - 1) := by
    apply A.sum_charge dp
    intro d hd T k j C
    obtain ⟨b,N,ob,le,win,near⟩ := block_near hs s3
      (hm.of_dvd_nat (Nat.dvd_of_mem_divisors hd))
    have jp : 0 < j := by
      by_contra! h
      obtain rfl : j=0 := by omega
      exact C.forbidden (N:=N) ob (s3.trans le) win
    apply C.block_charge (N:=N) g dp small jp
    constructor <;> linarith only [sep,near.1,near.2]
  exact le_trans ch (add_le_add (mul_le_mul_of_nonneg_left
    (by exact_mod_cast lj) dp.le) (mul_le_of_le_one_right (by positivity) less))

theorem Forest.block_explicit {s m e D : ℕ} {S : Finset ℕ}
    (H : Forest e (s*m) S) (ha : Odd (s*m)) (sl : 2*D+3 ≤ s) :
    D*m.divisors.card ≤ e + 4*D*3^D := by
  have g := crude_phase_gap D
  have bd : 4*3^(D:ℕ) ≤ (4:ℚ)*4^D :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) D) (by norm_num)
  have sep : (2:ℚ)/2^s ≤ 1/(4*3^D) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    have h : (2:ℚ)^(2*D+3) ≤ 2^s := pow_le_pow_right₀ (by norm_num) sl
    rw [pow_add,pow_mul,show (2:ℚ)^2 = 4 by norm_num] at h
    linarith
  have small : (1:ℚ)/(4*3^D) ≤ 1/4 := by
    have h : (1:ℚ) ≤ 3^D := one_le_pow₀ (by norm_num)
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have cost := H.block_bound ha g (by positivity) small (by omega) sep
  field_simp at cost
  have hq : (D:ℚ)*m.divisors.card ≤ e+4*D*3^D := by linarith only [cost]
  exact_mod_cast hq

#print axioms Forest.block_bound
#print axioms Forest.block_explicit
end UnitaryCore

/-!
# Removing a large divisor with small divisor count in Erdős 1052

For AaronChapman's H3 (#219757). The least divisor s reaching a threshold
is a prime times an integer below that threshold. Pairing complementary
divisors of the latter controls the loss in the divisor count.
-/

namespace UnitaryCore
open Finset
open scoped Pointwise

/-- Each pair of complementary divisors has a member at most √n. -/
lemma short_tau_sqrt (n : ℕ) : n.divisors.card ≤ 2 * Nat.sqrt n := by
  let I := Icc 1 (Nat.sqrt n)
  have cover : n.divisors ⊆ I ∪ I.image (fun d => n/d) := by
    intro d hd
    obtain ⟨dvd,nz⟩ := Nat.mem_divisors.mp hd
    have eq : n = d * (n/d) := (Nat.mul_div_cancel' dvd).symm
    rcases Nat.le_sqrt_of_eq_mul eq with lo|lo
    · exact mem_union_left _ (mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos dvd (Nat.pos_of_ne_zero nz),lo⟩)
    · have pos := Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd dvd) (Nat.pos_of_ne_zero nz)
      exact mem_union_right _ (mem_image.mpr ⟨n/d, mem_Icc.mpr ⟨pos,lo⟩,
        Nat.div_div_self dvd nz⟩)
  have ci : I.card = Nat.sqrt n := by simp [I, Nat.card_Icc]
  calc
    _ ≤ (I ∪ I.image (fun d => n/d)).card := card_le_card cover
    _ ≤ I.card + (I.image (fun d => n/d)).card := card_union_le _ _
    _ ≤ I.card + I.card := Nat.add_le_add_left card_image_le _
    _ = 2 * Nat.sqrt n := by rw [ci,two_mul]

/-- The divisor count is submultiplicative even without coprimality. -/
lemma short_tau_mul (a b : ℕ) :
    (a*b).divisors.card ≤ a.divisors.card * b.divisors.card := by
  rw [Nat.divisors_mul]
  exact Finset.card_mul_le

/-- Split off a divisor of size at least 2D+3 while retaining at least
a 1/(4√(2D+3)) fraction of the divisor count in the cofactor. -/
theorem short_divisor {a D : ℕ} (ha : 0 < a) (hd : 1 ≤ D) :
    a < 2*D+3 ∨ ∃ s m : ℕ, a = s*m ∧ 2*D+3 ≤ s ∧
      a.divisors.card ≤ 4*(Nat.sqrt (2*D+3))*m.divisors.card := by
  rcases lt_or_ge a (2*D+3) with small|large
  · exact Or.inl small
  right
  have E : ∃ s : ℕ, s ∣ a ∧ 2*D+3 ≤ s := ⟨a,dvd_refl _,large⟩
  let s := Nat.find E
  have hs : s ∣ a ∧ 2*D+3 ≤ s := Nat.find_spec E
  have s1 : 1 < s := by omega
  obtain ⟨p,prime,pdv⟩ := Nat.exists_prime_and_dvd s1.ne'
  obtain ⟨b,hb⟩ := pdv
  have bpos : 0 < b := Nat.pos_of_dvd_of_pos
    ((dvd_mul_left b p).trans (hb ▸ hs.1)) ha
  have bs : b < s := by
    calc b = 1*b := (one_mul b).symm
         _ < p*b := Nat.mul_lt_mul_of_pos_right prime.one_lt bpos
         _ = s := hb.symm
  have bt : b < 2*D+3 := by
    by_contra! ge
    have div : b ∣ s := hb ▸ dvd_mul_left b p
    exact Nat.find_min E bs ⟨div.trans hs.1,ge⟩
  have bound : s.divisors.card ≤ 4 * Nat.sqrt (2*D+3) := by
    have cp : p.divisors.card = 2 := by simp [prime.divisors, prime.ne_one.symm]
    calc
      _ = (p*b).divisors.card := by rw [hb]
      _ ≤ p.divisors.card * b.divisors.card := short_tau_mul p b
      _ ≤ 2 * (2 * Nat.sqrt (2*D+3)) := by
        rw [cp]
        exact Nat.mul_le_mul_left 2 ((short_tau_sqrt b).trans
          (Nat.mul_le_mul_left 2 (Nat.sqrt_le_sqrt bt.le)))
      _ = 4 * Nat.sqrt (2*D+3) := by ring
  obtain ⟨m,eq⟩ := hs.1
  refine ⟨s,m,eq,hs.2,?_⟩
  rw [eq]
  exact (short_tau_mul s m).trans (Nat.mul_le_mul_right _ bound)

#print axioms short_divisor

end UnitaryCore

/-! The divisor count is uniformly sublinear in the ternary exponent.
The constant here is chosen for a short, effective proof. -/
namespace UnitaryCore
open Finset

theorem Forest.scale {a e D M : ℕ} {S : Finset ℕ}
    (H : Forest e a S) (ha : Odd a) (hd : 1 ≤ D)
    (fit : M*(4*Nat.sqrt (2*D+3)) ≤ D) :
    M*a.divisors.card ≤ e+4*D*3^D := by
  rcases short_divisor ha.pos hd with low|⟨s,m,rfl,sl,card⟩
  · have u := short_tau_sqrt a
    have v := Nat.sqrt_le_sqrt low.le
    have w : a.divisors.card ≤ 4*Nat.sqrt (2*D+3) := by omega
    have z : D ≤ 4*D*3^D := by
      have h := Nat.mul_le_mul_left (4*D) (show 1 ≤ 3^D from Nat.one_le_pow D 3 (by decide))
      omega
    exact (Nat.mul_le_mul_left M w).trans (fit.trans (by omega))
  · calc
      _ ≤ M*(4*Nat.sqrt (2*D+3)*m.divisors.card) := Nat.mul_le_mul_left M card
      _ = M*(4*Nat.sqrt (2*D+3))*m.divisors.card := by ring
      _ ≤ D*m.divisors.card := Nat.mul_le_mul_right _ fit
      _ ≤ _ := H.block_explicit ha sl

/-- An explicit effective upper bound, using D = 36 M². -/
theorem Forest.scale_explicit {a e : ℕ} {S : Finset ℕ} (H : Forest e a S) (ha : Odd a)
    {M : ℕ} (pos : 1 ≤ M) :
    M*a.divisors.card ≤ e+4*(36*M^2)*3^(36*M^2) := by
  have p : 1 ≤ M^2 := Nat.one_le_pow 2 M pos
  apply H.scale ha (by omega)
  have l : Nat.sqrt (2*(36*M^2)+3) ≤ 9*M := by
    have sq := Nat.sqrt_le_sqrt (show 2*(36*M^2)+3 ≤ (9*M)^2 by nlinarith only [p])
    simpa using sq
  exact (Nat.mul_le_mul_left M (Nat.mul_le_mul_left 4 l)).trans (by ring_nf; exact le_rfl)

/-- An integer form of τ(a) = o(e), with both quantifiers uniform in
a and in the support. The equation and primality suffice. -/
theorem divisor_sublinear (R : ℕ) :
    ∃ E : ℕ, ∀ e a : ℕ, ∀ S : Finset ℕ, E ≤ e → Odd a →
      Forest e a S → R*a.divisors.card ≤ e := by
  let M := 2*(R+1)
  let D := 36*M^2
  refine ⟨4*D*3^D,?_⟩
  intro e a S le ha H
  have h : M*a.divisors.card ≤ e+4*D*3^D :=
    H.scale_explicit ha (by unfold M; omega)
  dsimp only [M] at h
  nlinarith only [h,le]

#print axioms Forest.scale_explicit
#print axioms divisor_sublinear
end UnitaryCore

/-!
# Rational limits of upward prime chains

Independent partial argument for the Mersenne-leaf question in
AaronChapman's #219757. The prime forest viewpoint follows futurum-dev
(#65946), VestigeClub and adammcarter. This is a restriction on one
unbranched chain, not an assertion that a limiting forest has such a tail.
-/
namespace UnitaryCore
open Finset

private lemma motion_unique {x y z t u A : ℕ}
    (ht : y+A = 2^t*x) (hu : z+A = 2^u*x)
    (hy : 0 < y) (hz : z ≤ A) : u ≤ t := by
  by_contra! h
  have pw : 2^(t+1)*x ≤ 2^u*x :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) h)
  rw [pow_succ, mul_right_comm, ← ht, ← hu] at pw
  omega

private lemma motion_unique' {x y z t u A : ℕ}
    (ht : y+A = 2^t*x) (hu : z+A = 2^u*x)
    (hy : 0 < y ∧ y ≤ A) (hz : 0 < z ∧ z ≤ A) : t = u ∧ y = z := by
  have eq := Nat.le_antisymm (motion_unique hu ht hz.1 hy.2)
      (motion_unique ht hu hy.1 hz.2)
  rw [eq, ← hu] at ht
  exact ⟨eq,by omega⟩

private lemma repeat_le {A N : ℕ} {D : ℕ → ℕ} (ha : A ≤ N)
    (small : ∀ n ≤ N, 0 < D n ∧ D n ≤ A) :
    ∃ i h : ℕ, i ≤ A ∧ 0 < h ∧ i+h ≤ A ∧ D i = D (i+h) := by
  have toS : Set.MapsTo D (↑(range (A+1))) (↑(Icc 1 A)) := by
    intro n hn
    exact mem_Icc.mpr (small n (le_trans (Nat.le_of_lt_succ (mem_range.mp hn)) ha))
  have less : (Icc 1 A).card < (range (A+1)).card := by simp
  obtain ⟨i,hi,j,hj,hij,eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to less toS
  have il := mem_range.mp hi
  have jl := mem_range.mp hj
  rcases lt_or_gt_of_ne hij with l|l
  · refine ⟨i,j-i,by omega,by omega,by omega,?_⟩
    rwa [Nat.add_sub_of_le l.le]
  · refine ⟨j,i-j,by omega,by omega,by omega,?_⟩
    rw [Nat.add_sub_of_le l.le,eq]

private lemma residue_collision {m : ℕ} (pm : 0 < m) (p : ℕ → ℕ) :
    ∃ r s : ℕ, r < s ∧ s ≤ m ∧ p r ≡ p s [MOD m] := by
  have toS : Set.MapsTo (fun n => p n % m) (↑(range (m+1))) (↑(range m)) :=
    fun x _ => mem_range.mpr (Nat.mod_lt _ pm)
  have less : (range m).card < (range (m+1)).card := by simp
  obtain ⟨i,hi,j,hj,hij,eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to less toS
  have il := mem_range.mp hi
  have jl := mem_range.mp hj
  rcases lt_or_gt_of_ne hij with l|l
  · exact ⟨i,j,l,by omega,eq⟩
  · exact ⟨j,i,l,by omega,eq.symm⟩

/-- A finite impossibility test. The defects run through at most A values,
and every repeated value forces a periodic affine map on prime residues.
The first A+1 primes suffice to specify a length past which the chain must fail. -/
theorem no_long_defect {p t D : ℕ → ℕ} {A N : ℕ}
    (prime : ∀ n ≤ N, (p n).Prime) (big : ∀ n ≤ N, 2 < p n)
    (cost : ∀ n < N, 0 < t n)
    (step : ∀ n < N, p (n+1)+1 = 2^(t n)*p n)
    (carry : ∀ n < N, D (n+1)+A = 2^(t n)*D n)
    (small : ∀ n ≤ N, 0 < D n ∧ D n ≤ A)
    (long : ∀ i ≤ A, i + A*p i ≤ N) : False := by
  have ha : A ≤ N := (Nat.le_add_right _ _).trans (long A le_rfl)
  obtain ⟨i,h,ia,hp,ihA,d0⟩ := repeat_le ha small
  have inN := ia.trans ha
  have pi := prime i inN
  have bi := big i inN
  have bound (r : ℕ) (hr : r ≤ p i) : i+h*r ≤ N :=
    (Nat.add_le_add_left (Nat.mul_le_mul (by omega : h ≤ A) hr) i).trans (long i ia)
  have same (x y k : ℕ) (dx : D x = D y) (nx : x+k < N) (ny : y+k < N) :
      t (x+k) = t (y+k) ∧ D (x+k+1) = D (y+k+1) := by
    induction k with
    | zero =>
      exact motion_unique' (carry _ nx) (by rw [dx]; exact carry _ ny)
        (small _ nx) (small _ ny)
    | succ k ih =>
      have dp := (ih (by omega) (by omega)).2
      exact motion_unique' (carry _ nx) (by rw [← Nat.add_assoc x k 1,dp]; exact carry _ ny)
        (small _ nx) (small _ ny)
  have per (r : ℕ) (hr : r ≤ p i) : D i = D (i+h*r) := by
    induction r with
    | zero => simp
    | succ r ih =>
      have hn := bound (r+1) hr
      rw [Nat.mul_succ] at hn ⊢
      cases e : h*r with
      | zero => simpa only [zero_add] using d0
      | succ l =>
        rw [e] at hn
        have pd := (same i (i+h) l d0 (by omega) (by omega)).2
        have di := ih (by omega)
        rw [e, ← Nat.add_assoc] at di
        exact di.trans (pd.trans (by congr 1; omega))
  obtain ⟨r,s,rs,sp,mod⟩ := residue_collision pi.pos (fun n => p (i+h*n))
  let j := i + h*(s-r)
  have ij : i < j := Nat.lt_add_of_pos_right (Nat.mul_pos hp (by omega))
  have sum : j + h*r = i+h*s := by
    dsimp [j]
    rw [Nat.add_assoc, ← Nat.mul_add, Nat.sub_add_cancel rs.le]
  have boundj : j + h*r ≤ N := sum ▸ bound s sp
  have dj : D i = D j := per (s-r) (by omega)
  have back (k : ℕ) (hk : j+k ≤ N) (con : p (i+k) ≡ p (j+k) [MOD p i]) :
      p i ≡ p j [MOD p i] := by
    induction k with
    | zero => exact con
    | succ k ih =>
      have eq := (same i j k dj (by omega) (by omega)).1
      have c := con.add_right 1
      rw [← Nat.add_assoc,← Nat.add_assoc,step (i+k) (by omega),step (j+k) (by omega),eq] at c
      have cop : (p i).Coprime 2 :=
        (Nat.coprime_two_left.mpr (pi.odd_of_ne_two (by omega))).symm
      exact ih (by omega) (Nat.ModEq.cancel_left_of_coprime (cop.pow_right _) c)
  have congr := back (h*r) boundj (by rw [sum]; exact mod)
  have dv : p i ∣ p j := Nat.modEq_zero_iff_dvd.mp
    (congr.symm.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl))
  have equal := (Nat.prime_dvd_prime_iff_eq pi (prime j (by omega))).mp dv
  have inc (x : ℕ) (hx : x < N) : p x < p (x+1) := by
    have lt := big x hx.le
    have m := Nat.mul_le_mul_right (p x) (Nat.pow_le_pow_right
      (by decide : 0 < 2) (show 1 ≤ t x from cost x hx))
    rw [pow_one, ← step x hx] at m
    omega
  have mono (x : ℕ) (hx : i < x) (hn : x ≤ N) : p i < p x := by
    induction x with
    | zero => omega
    | succ x ih =>
      by_cases eq : i = x
      · rw [eq]; exact inc _ hn
      · exact (ih (by omega) (by omega)).trans (inc _ hn)
  exact (mono j ij (by omega)).ne equal

theorem no_bounded_defect {p t D : ℕ → ℕ} {A : ℕ}
    (prime : ∀ n, (p n).Prime) (big : ∀ n, 2 < p n)
    (cost : ∀ n, 0 < t n)
    (step : ∀ n, p (n+1)+1 = 2^(t n)*p n)
    (carry : ∀ n, D (n+1)+A = 2^(t n)*D n)
    (small : ∀ n, 0 < D n ∧ D n ≤ A) : False := by
  let f := fun i => i + A*p i
  exact no_long_defect (N := (range (A+1)).sup f)
    (fun n _ => prime n) (fun n _ => big n) (fun n _ => cost n) (fun n _ => step n)
    (fun n _ => carry n) (fun n _ => small n)
    (fun i h => le_sup (f := f) (mem_range.mpr (by omega : i < A+1)))


open Filter Topology

private lemma chain_bounds {p t K : ℕ → ℕ}
    (cost : ∀ n, 0 < t n)
    (step : ∀ n, p (n+1)+1 = 2^(t n)*p n)
    (index : ∀ n, K (n+1) = K n + t n) :
    StrictAnti (fun n => (p n : ℝ)/2^K n) ∧
    Monotone (fun n => ((p n : ℝ)-1)/2^K n) := by
  have h (n) : (p (n+1) : ℝ) + 1 = (2:ℝ)^t n*p n := by exact_mod_cast step n
  constructor
  · apply strictAnti_nat_of_succ_lt
    intro n
    rw [index,pow_add,div_lt_div_iff₀ (by positivity) (by positivity)]
    have hh := mul_lt_mul_of_pos_right
      (show (p (n+1) : ℝ) < (2:ℝ)^t n*p n by linarith [h n])
      (by positivity : (0:ℝ)<2^K n)
    linarith only [hh]
  · apply monotone_nat_of_le_succ
    intro n
    rw [index,pow_add,div_le_div_iff₀ (by positivity) (by positivity)]
    have hp : (2:ℝ) ≤ 2^t n := by
      exact_mod_cast (show 2 ≤ 2^t n from Nat.pow_le_pow_right
        (by decide : 0<2) (show 1 ≤ t n from cost n))
    have hh := mul_le_mul_of_nonneg_right
      (show ((p n : ℝ)-1)*2^t n ≤ (p (n+1) : ℝ)-1 by linarith [h n])
      (by positivity : (0:ℝ) ≤ 2^K n)
    linarith only [hh]

/-- A rational number cannot stay in every shrinking chain interval. -/
theorem no_rational_window {p t K : ℕ → ℕ} {A B : ℕ}
    (prime : ∀ n, (p n).Prime) (big : ∀ n, 2 < p n)
    (cost : ∀ n, 0 < t n)
    (step : ∀ n, p (n+1)+1 = 2^(t n)*p n)
    (index : ∀ n, K (n+1) = K n + t n)
    (pos : 0 < A)
    (window : ∀ n, ((p n : ℝ)-1)/2^K n ≤ (B:ℝ)/A ∧ (B:ℝ)/A < (p n:ℝ)/2^K n) :
    False := by
  let D := fun n => A*p n - B*2^K n
  have small (n) : 0 < D n ∧ D n ≤ A := by
    obtain ⟨lo,hi⟩ := window n
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at lo
    rw [div_lt_div_iff₀ (by positivity) (by positivity)] at hi
    have up : A*p n ≤ B*2^K n+A := by
      exact_mod_cast (show (A:ℝ)*p n ≤ (B:ℝ)*2^K n+A by linarith only [lo])
    have dn : B*2^K n < A*p n := by
      exact_mod_cast (show (B:ℝ)*2^K n < (A:ℝ)*p n by linarith only [hi])
    dsimp [D]
    omega
  have eq (n) : D n + B*2^K n = A*p n := Nat.sub_add_cancel
    (by have h := (small n).1; dsimp [D] at h; omega)
  apply no_bounded_defect prime big cost step _ small
  intro n
  apply Nat.add_right_cancel (m := B*2^K (n+1))
  calc
    D (n+1)+A+B*2^K (n+1) = A*p (n+1)+A := by rw [add_right_comm,eq]
    _ = A*(p (n+1)+1) := by ring
    _ = 2^(t n)*(A*p n) := by rw [step]; ring
    _ = 2^(t n)*D n + B*2^K (n+1) := by rw [← eq,index,pow_add]; ring

/-- An infinite odd-prime chain with pₙ₊₁ = 2^tₙ pₙ − 1 always has a positive
irrational normalized limit, including chains whose exponents are unbounded. -/
theorem chain_irrational {p t K : ℕ → ℕ}
    (prime : ∀ n, (p n).Prime) (big : ∀ n, 2 < p n)
    (cost : ∀ n, 0 < t n)
    (step : ∀ n, p (n+1)+1 = 2^(t n)*p n)
    (index : ∀ n, K (n+1) = K n + t n) :
    ∃ x : ℝ, 0 < x ∧ Irrational x ∧
      Tendsto (fun n => (p n : ℝ)/2^K n) atTop (𝓝 x) := by
  let f := fun n => (p n : ℝ)/2^K n
  let g := fun n => ((p n : ℝ)-1)/2^K n
  obtain ⟨anti,mono⟩ := chain_bounds cost step index
  have gf (n) : g n < f n := div_lt_div_of_pos_right (sub_lt_self _ zero_lt_one) (by positivity)
  have h0 : (1 : ℝ) < p 0 := by exact_mod_cast (show 1 < p 0 by have := big 0; omega)
  have pos : 0 < g 0 := div_pos (sub_pos.mpr h0) (by positivity)
  have bounded : BddBelow (Set.range f) := by
    refine ⟨g 0,?_⟩
    rintro _ ⟨n,rfl⟩
    exact (mono (Nat.zero_le n)).trans (gf n).le
  let x := ⨅ i, f i
  have lim : Tendsto f atTop (𝓝 x) := tendsto_atTop_ciInf anti.antitone bounded
  have win (n) : g n ≤ x ∧ x < f n := by
    constructor
    · apply ge_of_tendsto lim
      filter_upwards [eventually_ge_atTop n] with m h
      exact (mono h).trans (gf m).le
    · exact (ciInf_le bounded (n+1)).trans_lt (anti (Nat.lt_succ_self _))
  have xpos := pos.trans_le (win 0).1
  refine ⟨x,xpos,?_,lim⟩
  rintro ⟨q,hq⟩
  have nn : 0 ≤ q := by exact_mod_cast (show (0:ℝ) ≤ q by rw [hq]; exact xpos.le)
  have eq : x = (q.num.toNat:ℝ)/q.den := by
    rw [← hq,Rat.cast_def]
    congr 1
    exact_mod_cast (Int.toNat_of_nonneg (Rat.num_nonneg.mpr nn)).symm
  exact no_rational_window prime big cost step index q.den_pos
    (B := q.num.toNat) (fun n => by rw [← eq]; exact win n)


/-- Every infinite unary prime chain has irrational total abundance. -/
theorem chain_abundance_irrational {p t : ℕ → ℕ}
    (prime : ∀ n, (p n).Prime) (big : ∀ n, 2 < p n)
    (cost : ∀ n, 0 < t n)
    (step : ∀ n, p (n+1)+1 = 2^(t n)*p n) :
    ∃ x : ℝ, 0 < x ∧ Irrational x ∧
      Tendsto (fun n => ∏ i ∈ range n, ((p (i+1) : ℝ)+1)/p (i+1)) atTop (𝓝 x) := by
  let K := fun n => ∑ i ∈ range n, t i
  have index (n) : K (n+1) = K n + t n := sum_range_succ t n
  obtain ⟨x,pos,irr,lim⟩ := chain_irrational prime big cost step index
  have hp (n) : 0 < (p n : ℝ) := by exact_mod_cast (prime n).pos
  have eq (n) : (∏ i ∈ range n, ((p (i+1) : ℝ)+1)/p (i+1)) =
      (p 0 : ℝ) / ((p n : ℝ) / 2^K n) := by
    induction n with
    | zero => simp [K,(hp 0).ne']
    | succ n ih =>
      have h : (p (n+1) : ℝ) + 1 = (2:ℝ)^t n*p n := by exact_mod_cast step n
      rw [prod_range_succ,ih,h,index,pow_add]
      have hn := hp n
      have hs := hp (n+1)
      field_simp
  refine ⟨(p 0 : ℝ)/x,div_pos (hp 0) pos,irr.natCast_div (prime 0).ne_zero,?_⟩
  simp_rw [eq]
  exact tendsto_const_nhds.div lim pos.ne'

#print axioms no_long_defect
#print axioms no_bounded_defect
#print axioms no_rational_window
#print axioms chain_irrational
#print axioms chain_abundance_irrational
end UnitaryCore

/-!
# Prefix counts in the prime forest for Erdős 1052

For AaronChapman's H3 (#219757), following the forest viewpoint of
futurum-dev (#65946), VestigeClub and adammcarter. The spacing proof
adapts `Packet.pure_leaf` and `Packet.tips_gap` to individual tips. The
injection from internal vertices to children follows `Packet.endpoint_prod`
with its image restricted to the preceding dyadic prefix.
-/

namespace UnitaryCore
open Finset

/-- Every tip outside bad S is a Mersenne prime of odd exponent. -/
lemma Forest.tip_mersenne {e a p : ℕ} {S : Finset ℕ} (H : Forest e a S)
    (mp : p ∈ tips S) (np : p ∉ bad S) :
    ∃ m : ℕ, Odd m ∧ 3 ≤ m ∧ 1+p = 2^m := by
  obtain ⟨mem,pow⟩ := mem_filter.mp ((mem_union.mp (H.tip_cover mp)).resolve_right np)
  let m := (1+p).factorization 2
  have eq : 2^m = 1+p := by
    simpa only [pow, Nat.mul_one] using Nat.ordProj_mul_ordCompl_eq_self (1+p) 2
  have pm : m.Prime := by
    have h : p = mersenne m := by unfold mersenne; omega
    exact Nat.Prime.of_mersenne (h ▸ H.primes p mem)
  have ne : m ≠ 2 := by
    have := H.large p mem
    intro h
    rw [h] at eq
    omega
  have := pm.two_le
  exact ⟨m,pm.odd_of_ne_two ne,by omega,eq.symm⟩

/-- The successors of two distinct tips outside bad S differ by a factor of at least four. -/
theorem Forest.tip_gap {e a p q : ℕ} {S : Finset ℕ} (H : Forest e a S)
    (mp : p ∈ tips S) (mq : q ∈ tips S) (np : p ∉ bad S) (nq : q ∉ bad S)
    (pq : p < q) : 4*(1+p) ≤ 1+q := by
  obtain ⟨m,om,_,em⟩ := H.tip_mersenne mp np
  obtain ⟨n,on',_,en⟩ := H.tip_mersenne mq nq
  have a : m<n := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0<2) h
    omega
  have h := Nat.odd_iff.mp om
  have h' := Nat.odd_iff.mp on'
  rw [em,en,show 4*(2:ℕ)^m=2^(m+2) by ring]
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- In a prefix of length n, all tips lie in bad S or have exponent at most n. -/
lemma Forest.prefix_tips {e a : ℕ} {S : Finset ℕ} (H : Forest e a S)
    (ha : Odd a) (n : ℕ) :
    ((tips S).filter (fun p => p < 2^n)).card ≤ e+n+1 := by
  have sub : (tips S).filter (fun p => p < 2^n) ⊆ bad S ∪ (range (n+1)).image mersenne := by
    intro p hp
    obtain ⟨mp,ub⟩ := mem_filter.mp hp
    by_cases b : p ∈ bad S
    · exact mem_union_left _ b
    obtain ⟨m,_,_,eq⟩ := H.tip_mersenne mp b
    have mn : m ≤ n := by
      by_contra! gt
      have h := Nat.pow_le_pow_right (by decide : 0 < 2) (show n+1 ≤ m from gt)
      rw [pow_succ] at h
      omega
    exact mem_union_right _ (mem_image.mpr ⟨m,mem_range.mpr (by omega),
      by unfold mersenne; omega⟩)
  have cap : (bad S).card ≤ e := by have := H.budget ha; omega
  calc
    _ ≤ (bad S ∪ (range (n+1)).image mersenne).card := card_le_card sub
    _ ≤ (bad S).card + ((range (n+1)).image mersenne).card := card_union_le _ _
    _ ≤ e + (range (n+1)).card := Nat.add_le_add cap card_image_le
    _ = e+n+1 := by rw [card_range,add_assoc]

/-- A child of a vertex below 2^(n+1) lies strictly below 2^n. -/
lemma Forest.child_prefix {e a q p n : ℕ} {S : Finset ℕ} (H : Forest e a S)
    (mq : q ∈ S) (mp : p ∈ S) (div : p ∣ 1+q) (lt : q < 2^(n+1)) :
    p < 2^n := by
  have qo := (H.primes q mq).odd_of_ne_two (by have := H.large q mq; omega)
  have po := (H.primes p mp).odd_of_ne_two (by have := H.large p mp; omega)
  have q2 := Nat.odd_iff.mp qo
  have dv := (Nat.coprime_two_left.mpr po).mul_dvd_of_dvd_of_dvd (by omega : 2 ∣ 1+q) div
  have le := Nat.le_of_dvd (by omega : 0 < 1+q) dv
  rw [pow_succ] at lt
  have ne : p ≠ 2^n := by
    intro eq
    have d : p ∣ 2 := (H.primes p mp).dvd_of_dvd_pow (dvd_of_eq eq)
    exact (H.large p mp).not_ge ((Nat.le_of_dvd (by decide : 0 < 2) d).trans (by decide))
  omega

/-- Inject internal vertices into the preceding dyadic prefix using one child each. -/
lemma Forest.prefix_step {e a : ℕ} {S : Finset ℕ} (H : Forest e a S) (n : ℕ) :
    (S.filter (fun p => p < 2^(n+1))).card ≤
      (S.filter (fun p => p < 2^n)).card + ((tips S).filter (fun p => p < 2^(n+1))).card := by
  classical
  let P := S.filter (fun p => p < 2^(n+1))
  let T := (tips S).filter (fun p => p < 2^(n+1))
  let N := P \ T
  have ts : T ⊆ P := by
    intro p hp
    obtain ⟨mp,lt⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨(mem_filter.mp mp).1,lt⟩
  have ns : N ⊆ P := sdiff_subset
  have child : ∀ q ∈ N, ∃ p, p ∈ S ∧ p ∣ 1+q := by
    intro q hq
    obtain ⟨mq,lt⟩ := mem_filter.mp (ns hq)
    have ne : (kids S q).card ≠ 0 := fun he =>
      (mem_sdiff.mp hq).2 (mem_filter.mpr ⟨mem_filter.mpr ⟨mq,he⟩,lt⟩)
    obtain ⟨p,hp⟩ := card_pos.mp (Nat.pos_of_ne_zero ne)
    exact ⟨p,mem_filter.mp hp⟩
  choose! f hf using child
  have fi : Set.InjOn f ↑N := by
    intro q hq r hr eq
    have d := (hf q hq).2
    rw [eq] at d
    exact H.whole.one_parent (hf r hr).1 (mem_filter.mp (ns hq)).1
      (mem_filter.mp (ns hr)).1 d (hf r hr).2
  have sub : N.image f ⊆ S.filter (fun p => p < 2^n) := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    obtain ⟨mq,lt⟩ := mem_filter.mp (ns hq)
    obtain ⟨mp,dv⟩ := hf q hq
    exact mem_filter.mpr ⟨mp,H.child_prefix mq mp dv lt⟩
  have bound := card_le_card sub
  rw [card_image_of_injOn fi] at bound
  change P.card ≤ _ + T.card
  rw [← card_sdiff_add_card_eq_card ts]
  exact Nat.add_le_add_right bound _

/-- A uniform polynomial bound on the number of vertices below 2^n. -/
theorem Forest.prefix_bound {e a : ℕ} {S : Finset ℕ} (H : Forest e a S)
    (ha : Odd a) (n : ℕ) :
    (S.filter (fun p => p < 2^n)).card ≤ (n+1)*(e+n+1) := by
  induction n with
  | zero =>
    have em : S.filter (fun p => p < 2^0) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro p hp
      have := H.large p hp
      omega
    rw [em,card_empty]
    exact Nat.zero_le _
  | succ n ih =>
    apply (H.prefix_step n).trans
    have h := H.prefix_tips ha (n+1)
    exact (Nat.add_le_add ih h).trans (by nlinarith)

#print axioms Forest.prefix_bound
#print axioms Forest.tip_gap

end UnitaryCore

/-!
# Uniform control of the contribution from large primes

The number of vertices below 2^n is at most (n+1)(e+n+1).
A telescoping upper bound works simultaneously for every support,
so pointwise limits cannot lose abundance in the tail.
-/
namespace UnitaryCore
open Finset
def cut (S : Finset ℕ) (n : ℕ) := S.filter (fun p => p < 2^n)
def tailFee (e n : ℕ) : ℚ := 8*((e:ℚ)+n+4)^2/2^n
def shellFee (e n : ℕ) : ℚ := ((n:ℚ)+2)*(e+n+2)/2^n
def aim (e : ℕ) : ℚ := (1+3^e)/(2*3^e)

lemma fee_next (e n : ℕ) : shellFee e n + tailFee e (n+1) ≤ tailFee e n := by
  unfold shellFee tailFee
  push_cast
  rw [pow_succ (2:ℚ) n]
  field_simp
  nlinarith [show (0:ℚ) ≤ n by positivity,show (0:ℚ) ≤ e by positivity,
    show (0:ℚ) ≤ n*e by positivity]

lemma next_estimate {S : Finset ℕ} {n e : ℕ}
    (h : (cut S (n+1)).card ≤ (n+1+1)*(e+(n+1)+1)) :
    (∑ p ∈ S.filter (fun p => 2^n ≤ p ∧ p < 2^(n+1)), (1:ℚ)/((p:ℚ)+1)) ≤
      shellFee e n := by
  let U := S.filter (fun p => 2^n ≤ p ∧ p < 2^(n+1))
  have sub : U ⊆ cut S (n+1) := by
    intro p hp
    obtain ⟨hp,_,u⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hp,u⟩
  have c := (card_le_card sub).trans h
  have d : (U.card:ℚ) ≤ ((n:ℚ)+2)*(e+n+2) := by
    have t : U.card ≤ (n+2)*(e+n+2) := by simpa only [Nat.add_assoc] using c
    exact_mod_cast t
  calc
    _ ≤ ∑ _p ∈ U, (1:ℚ)/2^n := by
      apply Finset.sum_le_sum
      intro p hp
      have lo : (2:ℚ)^n ≤ p := by exact_mod_cast (mem_filter.mp hp).2.1
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    _ = (U.card:ℚ)/2^n := by rw [sum_const,nsmul_eq_mul,mul_one_div]
    _ ≤ _ := div_le_div_of_nonneg_right d (by positivity)

lemma sum_tail {S : Finset ℕ} {e : ℕ}
    (h : ∀ m, (cut S m).card ≤ (m+1)*(e+m+1)) (n : ℕ) :
    (∑ p ∈ S.filter (fun p => 2^n ≤ p), (1:ℚ)/((p:ℚ)+1)) ≤ tailFee e n := by
  suffices ans : ∀ M : ℕ, ∀ j : ℕ, (∀ p ∈ S, p < 2^(j+M)) →
      (∑ p ∈ S.filter (fun p => 2^j ≤ p), (1:ℚ)/((p:ℚ)+1)) ≤ tailFee e j by
    apply ans (S.sup id)
    intro p hp
    have le : p ≤ S.sup id := Finset.le_sup (f:=id) hp
    exact lt_of_le_of_lt (by omega) Nat.lt_two_pow_self
  intro M
  induction M with
  | zero =>
    intro j ub
    have nil : S.filter (fun p => 2^j ≤ p) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro p hp
      obtain ⟨hp,u⟩ := mem_filter.mp hp
      exact not_lt.mpr u (ub p hp)
    rw [nil,sum_empty]
    unfold tailFee
    positivity
  | succ M ih =>
    intro j ub
    have later := ih (j+1) (by rwa [show j+1+M=j+M.succ by omega])
    rw [← sum_filter_add_sum_filter_not _ (fun p => p < 2^(j+1)),filter_filter,filter_filter]
    have eq : (fun p : ℕ => 2^j ≤ p ∧ ¬p < 2^(j+1)) = (fun p => 2^(j+1) ≤ p) := by
      funext p
      have : (2:ℕ)^j ≤ 2^(j+1) := Nat.pow_le_pow_right (by decide) (by omega)
      exact propext (by omega)
    have eqs : S.filter (fun p : ℕ => 2^j ≤ p ∧ ¬p < 2^(j+1)) = S.filter (fun p => 2^(j+1) ≤ p) := by
      apply filter_congr
      intro p _
      exact iff_of_eq (congrFun eq p)
    rw [eqs]
    exact (add_le_add (next_estimate (h (j+1))) later).trans (fee_next e j)

lemma packet_envelope {e x k j : ℕ} {S : Finset ℕ} (H : Packet x k j S)
    (h : ∀ m, (cut S m).card ≤ (m+1)*(e+m+1)) (n : ℕ) :
    invAb S ≤ invAb (cut S n) ∧ invAb (cut S n) ≤ invAb S + tailFee e n := by
  let U := S.filter (fun p => 2^n ≤ p)
  let L := cut S n
  have sub : L ⊆ S := filter_subset _ _
  have low : 0 ≤ invAb L := Finset.prod_nonneg (fun p hp => (ratio_pos (H.big _ (sub hp))).le)
  have up : invAb L ≤ 1 := Finset.prod_le_one
    (fun p hp => (ratio_pos (H.big _ (sub hp))).le) (fun _ _ => ratio_le _)
  have eq : invAb S = invAb L * invAb U := by
    unfold invAb
    simpa [L,U,cut] using (prod_filter_mul_prod_filter_not S (fun p => p < 2^n) ratio).symm
  have tm : 1-tailFee e n ≤ invAb U := by
    have b : 1-tailFee e n ≤ 1 - ∑ p ∈ U, (1:ℚ)/((p:ℚ)+1) :=
      sub_le_sub_left (sum_tail h n) 1
    apply b.trans
    apply le_trans (product_union _ (fun _ _ => by positivity) (fun i _ =>
      (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α:=ℚ) i])))
    exact le_of_eq (Finset.prod_congr rfl (fun p _ => by unfold ratio; field_simp; ring))
  constructor
  · exact Finset.prod_le_prod_of_subset_of_le_one sub
      (fun p hp => (ratio_pos (H.big p hp)).le) (fun p _ _ => ratio_le p)
  · rw [eq]
    change invAb L ≤ _
    have p : 0 ≤ tailFee e n := by unfold tailFee; positivity
    nlinarith only [mul_le_mul_of_nonneg_left tm low,mul_le_mul_of_nonneg_right up p]

#print axioms packet_envelope
end UnitaryCore

/-!
# A compactness consequence of the exact H3

An unbounded family of finite supports has a subsequence whose
membership bits stabilize on every finite interval. Uniform tail
control makes the limiting inverse abundance a specific rational.
-/
namespace UnitaryCore
open Finset Filter Topology

def Huge (e : ℕ) := ∀ n : ℕ, ∃ a : ℕ, ∃ S : Finset ℕ, n ≤ a ∧ Odd a ∧ Forest e a S

def Eligible (e : ℕ) : Prop :=
  8 ≤ e ∧ Even e ∧ (1+3^e)%4 = 2 ∧
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → ¬ r^2 ∣ 1+3^e)

theorem failure_huge (fail : ¬ H3) : ∃ e, Eligible e ∧ Huge e := by
  by_contra! denied
  apply fail
  intro e he ev h4 hC
  have h := denied e ⟨he,ev,h4,hC⟩
  unfold Huge at h
  push Not at h
  obtain ⟨N,hn⟩ := h
  refine ⟨(Finset.Icc 3 ((1+2^N)*(1+3^e))).card,?_⟩
  intro a S _ ha _ _ _ sub pr _ bin ter eq
  have ub : a ≤ N := by
    by_contra! h
    exact hn a S h.le ha (from_registered pr bin ter eq)
  apply card_le_card
  apply Subset.trans (filter_subset _ _)
  apply Subset.trans sub
  exact Finset.Icc_subset_Icc (le_refl _) (Nat.mul_le_mul_right _
    (Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) ub) 1))

def initial (W : ℕ → Bool) (n : ℕ) : Finset ℕ := (range (2^n)).filter (fun p => W p)

lemma mem_initial {W : ℕ → Bool} {p n : ℕ} :
    p ∈ initial W n ↔ p < 2^n ∧ W p = true := by simp [initial]

def Approached (e : ℕ) (W : ℕ → Bool) : Prop :=
  ∀ n : ℕ, ∃ a : ℕ, ∃ S : Finset ℕ, n ≤ a ∧ Odd a ∧ Forest e a S ∧ cut S n = initial W n

theorem Huge.extract {e : ℕ} (h : Huge e) : ∃ W, Approached e W := by
  choose a S spec using h
  let u := fun n p => decide (p ∈ S n)
  obtain ⟨W,φ,mono,cv⟩ := CompactSpace.tendsto_subseq u
  refine ⟨W,fun n => ?_⟩
  have ev : ∀ᶠ k in atTop, ∀ p ∈ range (2^n), u (φ k) p = W p := by
    apply (eventually_all_finset _).mpr
    intro p _
    have s : {W p} ∈ 𝓝 (W p) := isOpen_discrete _ |>.mem_nhds (Set.mem_singleton _)
    exact (tendsto_pi_nhds.mp cv p) s
  obtain ⟨k,hk,st⟩ := ((eventually_ge_atTop n).and ev).exists
  obtain ⟨b,c,d⟩ := spec (φ k)
  refine ⟨a (φ k),S (φ k),hk.trans ((mono.id_le k).trans b),c,d,?_⟩
  ext p
  rw [cut,mem_filter,mem_initial]
  by_cases lo : p < 2^n
  · rw [← st p (mem_range.mpr lo)]
    simp [u,lo]
  · simp [lo]

lemma Forest.balance_value {e a : ℕ} {S : Finset ℕ} (H : Forest e a S) :
    invAb S = aim e * (1+1/2^a) := by
  rw [H.whole.invAb_eq,aim]
  push_cast
  rw [pow_succ (2:ℚ) a]
  field_simp
  ring

lemma aim_bounds (e : ℕ) : 0 < aim e ∧ aim e ≤ 1 := by
  unfold aim
  refine ⟨by positivity,?_⟩
  rw [div_le_iff₀ (by positivity)]
  linarith [show 1 ≤ (3:ℚ)^e from one_le_pow₀ (by norm_num)]

theorem Approached.band {e : ℕ} {W : ℕ → Bool} (h : Approached e W) (n : ℕ) :
    aim e < invAb (initial W n) ∧
    invAb (initial W n) ≤ aim e + (1:ℚ)/2^n + tailFee e n := by
  obtain ⟨a,S,low,ha,H,eq⟩ := h n
  obtain ⟨l,r⟩ := packet_envelope H.whole (e:=e) (H.prefix_bound ha) n
  rw [eq,H.balance_value] at l r
  obtain ⟨ap,au⟩ := aim_bounds e
  constructor
  · exact lt_of_lt_of_le (lt_mul_of_one_lt_right ap (by
      linarith [show (0:ℚ) < 1/2^a by positivity])) l
  · have t : (1:ℚ)/2^a ≤ 1/2^n := div_le_div_of_nonneg_left (by norm_num)
      (by positivity) (pow_le_pow_right₀ (by norm_num) low)
    have q := mul_le_mul_of_nonneg_right au (by positivity : (0:ℚ) ≤ 1/2^a)
    linarith only [q,t,r]

#print axioms failure_huge
#print axioms Huge.extract
#print axioms Approached.band
end UnitaryCore

/-! Infinite cores of rational abundance. All tests defining a core
apart from the universal quantification are local, without the varying
binary exponent and without a budget for the number of leaves. -/
namespace UnitaryCore
open Finset Filter Topology

structure LimitCore (e : ℕ) (W : ℕ → Bool) : Prop where
  prime : ∀ p, W p = true → p.Prime
  large : ∀ p, W p = true → 3 < p
  seed : ∀ p : ℕ, p.Prime → 3 < p → p ∣ 1+3^e → W p = true
  child : ∀ p q : ℕ, W q = true → p.Prime → 3 < p → p ∣ 1+q → W p = true
  unique : ∀ p q r : ℕ, W p = true → W q = true → W r = true →
    p ∣ 1+q → p ∣ 1+r → q = r
  budget : ∀ n, 1 + (bad (initial W n)).card ≤ e
  growth : ∀ n, (initial W n).card ≤ (n+1)*(e+n+1)
  band : ∀ n, aim e < invAb (initial W n) ∧
      invAb (initial W n) ≤ aim e + (1:ℚ)/2^n + tailFee e n

lemma Approached.matching {e : ℕ} {W : ℕ → Bool} (h : Approached e W) (n : ℕ) :
    ∃ a S, Forest e a S ∧ ∀ p ≤ n, (p ∈ S ↔ W p = true) := by
  obtain ⟨a,S,_,_,H,eq⟩ := h n
  refine ⟨a,S,H,fun p hp => ?_⟩
  have ub := hp.trans_lt Nat.lt_two_pow_self
  have m : p ∈ cut S n ↔ p ∈ initial W n := by rw [eq]
  simpa [cut,mem_initial,ub] using m

theorem Approached.core {e : ℕ} {W : ℕ → Bool} (h : Approached e W) : LimitCore e W := by
  constructor
  · intro p hp
    obtain ⟨a,S,H,m⟩ := h.matching p
    exact H.primes p ((m p le_rfl).mpr hp)
  · intro p hp
    obtain ⟨a,S,H,m⟩ := h.matching p
    exact H.large p ((m p le_rfl).mpr hp)
  · intro p pr lp dp
    obtain ⟨a,S,H,m⟩ := h.matching p
    exact (m p le_rfl).mp (H.core p pr (by omega) (by omega) dp)
  · intro p q hq pr lp dp
    obtain ⟨a,S,H,m⟩ := h.matching (p+q)
    exact (m p (by omega)).mp (H.whole.closed ((m q (by omega)).mpr hq) pr lp dp)
  · intro p q r hp hq hr dp dr
    obtain ⟨a,S,H,m⟩ := h.matching (p+q+r)
    exact H.whole.one_parent ((m p (by omega)).mpr hp) ((m q (by omega)).mpr hq)
      ((m r (by omega)).mpr hr) dp dr
  · intro n
    obtain ⟨a,S,_,ha,H,eq⟩ := h n
    have sub : bad (cut S n) ⊆ bad S := filter_subset_filter _ (filter_subset _ _)
    rw [← eq]
    have := card_le_card sub
    have := H.budget ha
    omega
  · intro n
    obtain ⟨a,S,_,ha,H,eq⟩ := h n
    rw [← eq]
    exact H.prefix_bound ha n
  · exact h.band

lemma fee_zero (e : ℕ) :
    Tendsto (fun n : ℕ => ((1:ℚ)/2^n + tailFee e n : ℚ) : ℕ → ℚ) atTop (𝓝 0) := by
  have h0 := tendsto_pow_const_div_const_pow_of_one_lt 0 (by norm_num : (1:ℝ)<2)
  have h1 := tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1:ℝ)<2)
  have h2 := tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num : (1:ℝ)<2)
  have h := (h0.const_mul (1+8*((e:ℝ)+4)^2)).add
    ((h1.const_mul (16*((e:ℝ)+4))).add (h2.const_mul 8))
  simp only [mul_zero,add_zero] at h
  rw [Rat.isEmbedding_coe_real.tendsto_nhds_iff]
  push_cast
  apply h.congr'
  filter_upwards with n
  simp only [Function.comp_apply,tailFee]
  push_cast
  ring

structure RationalTail (e : ℕ) (W : ℕ → Bool) (z : ℚ) : Prop where
  positive : 0 < z
  large : ∀ p, W p = true → 3 < p
  band : ∀ n, z < invAb (initial W n) ∧
    invAb (initial W n) ≤ z + (1:ℚ)/2^n + tailFee e n

theorem LimitCore.as_tail {e : ℕ} {W : ℕ → Bool} (C : LimitCore e W) :
    RationalTail e W (aim e) :=
  ⟨(aim_bounds e).1,C.large,C.band⟩

theorem RationalTail.limit {e : ℕ} {W : ℕ → Bool} {z : ℚ} (C : RationalTail e W z) :
    Tendsto (fun n => invAb (initial W n)) atTop (𝓝 z) := by
  have upper := (fee_zero e).const_add z
  rw [add_zero] at upper
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds upper
  · exact fun n => (C.band n).1.le
  · intro n
    simpa only [add_assoc] using (C.band n).2

theorem RationalTail.infinite {e : ℕ} {W : ℕ → Bool} {z : ℚ} (C : RationalTail e W z) :
    Set.Infinite {p | W p = true} := by
  intro fin
  obtain ⟨N,b⟩ := fin.bddAbove
  have eq : ∀ᶠ n in atTop, invAb (initial W n) = invAb (initial W N) := by
    filter_upwards [eventually_ge_atTop N] with n hn
    congr 1
    ext p
    rw [mem_initial,mem_initial]
    by_cases h : W p = true
    · have ub : p ≤ N := b h
      exact iff_of_true ⟨(ub.trans hn).trans_lt Nat.lt_two_pow_self,h⟩
        ⟨ub.trans_lt Nat.lt_two_pow_self,h⟩
    · simp [h]
  have lim : Tendsto (fun n => invAb (initial W n)) atTop (𝓝 (invAb (initial W N))) :=
    tendsto_const_nhds.congr' (eq.mono (fun _ h => h.symm))
  exact (C.band N).1.ne (tendsto_nhds_unique C.limit lim)

theorem failure_core (fail : ¬ H3) : ∃ e W, Eligible e ∧ LimitCore e W := by
  obtain ⟨e,he,hu⟩ := failure_huge fail
  obtain ⟨W,h⟩ := hu.extract
  exact ⟨e,W,he,h.core⟩

#print axioms RationalTail.limit
#print axioms RationalTail.infinite
#print axioms failure_core
end UnitaryCore

/-!
# One infinite chain cannot carry the entire tail of the limit
-/
namespace UnitaryCore
open Finset Filter Topology

def inside (W : ℕ → Bool) (S : Finset ℕ) : Prop := ∀ p ∈ S, W p = true

lemma RationalTail.mono {e : ℕ} {W : ℕ → Bool} {z : ℚ} (C : RationalTail e W z) {S T : Finset ℕ}
    (sub : S ⊆ T) (mem : inside W T) : invAb T ≤ invAb S :=
  Finset.prod_le_prod_of_subset_of_le_one sub
    (fun p hp => (ratio_pos (C.large p (mem p hp))).le) (fun p _ _ => ratio_le p)

lemma RationalTail.lower {e : ℕ} {W : ℕ → Bool} {z : ℚ} (C : RationalTail e W z) {S : Finset ℕ}
    (mem : inside W S) : z < invAb S := by
  let n := S.sup id
  have sub : S ⊆ initial W n := by
    intro p hp
    exact mem_initial.mpr ⟨lt_of_le_of_lt (Finset.le_sup (f:=id) hp)
      Nat.lt_two_pow_self,mem p hp⟩
  exact (C.band n).1.trans_le (C.mono sub (fun _ hp => (mem_initial.mp hp).2))

lemma RationalTail.cofinal {e : ℕ} {W : ℕ → Bool} {z : ℚ} (C : RationalTail e W z)
    {L : ℕ → Finset ℕ} (mem : ∀ n, inside W (L n))
    (exh : ∀ p, W p = true → ∀ᶠ n in atTop, p ∈ L n) :
    Tendsto (fun n => invAb (L n)) atTop (𝓝 z) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    exact Eventually.of_forall fun n => hb.trans (C.lower (mem n))
  · intro b hb
    obtain ⟨m,hi⟩ := (C.limit.eventually (gt_mem_nhds hb)).exists
    have ev : ∀ᶠ n in atTop, ∀ p ∈ initial W m, p ∈ L n := by
      apply (eventually_all_finset _).mpr
      exact fun p hp => exh p (mem_initial.mp hp).2
    filter_upwards [ev] with n hn
    exact lt_of_le_of_lt (C.mono (fun {p} hp => hn p hp) (mem n)) hi

/-- After removing a finite subset, exactly the distinct primes
p₁,p₂,... remain. The initial predecessor p₀ may belong to the
finite subset. Only the tail must be disjoint. -/
def OneTail (W : ℕ → Bool) : Prop :=
  ∃ F : Finset ℕ, ∃ p t : ℕ → ℕ,
    (∀ n, (p n).Prime) ∧ (∀ n, 2 < p n) ∧ (∀ n, 0 < t n) ∧
    (∀ n, p (n+1)+1 = 2^(t n)*p n) ∧
    (∀ i, p (i+1) ∉ F) ∧
    ∀ q : ℕ, W q = true ↔ q ∈ F ∨ ∃ i, q = p (i+1)

theorem RationalTail.no_one_tail {e : ℕ} {W : ℕ → Bool} {z : ℚ} (C : RationalTail e W z) :
    ¬ OneTail W := by
  rintro ⟨F,p,t,hp,big,cost,step,dis,cover⟩
  have inc : StrictMono p := by
    apply strictMono_nat_of_lt_succ
    intro n
    have two : 2 ≤ (2:ℕ)^t n := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (cost n)
    have lower := Nat.mul_le_mul_right (p n) two
    have := big n
    rw [← step] at lower
    omega
  let f := fun i => p (i+1)
  let L := fun n => F ∪ (range n).image f
  have mem : ∀ n, inside W (L n) := by
    intro n q hq
    apply (cover q).mpr
    rcases mem_union.mp hq with l|r
    · exact Or.inl l
    obtain ⟨i,_,eq⟩ := mem_image.mp r
    exact Or.inr ⟨i,eq.symm⟩
  have exh : ∀ q, W q = true → ∀ᶠ n in atTop, q ∈ L n := by
    intro q hq
    rcases (cover q).mp hq with hf|⟨i,rfl⟩
    · exact Eventually.of_forall fun n => mem_union.mpr (Or.inl hf)
    filter_upwards [eventually_gt_atTop i] with n h
    exact mem_union.mpr (Or.inr (mem_image.mpr ⟨i,mem_range.mpr h,rfl⟩))
  have cv : Tendsto (fun n => (invAb (L n):ℝ)) atTop (𝓝 (z : ℝ)) :=
    Rat.isEmbedding_coe_real.continuous.continuousAt.tendsto.comp (C.cofinal mem exh)
  obtain ⟨x,_,irr,lim⟩ := chain_abundance_irrational hp big cost step
  have eq (n : ℕ) :
      (invAb (L n):ℝ) * (∏ i ∈ range n, ((p (i+1) : ℝ)+1)/p (i+1)) = invAb F := by
    have sj : Disjoint F ((range n).image f) := by
      rw [disjoint_left]
      intro q hq hu
      obtain ⟨i,_,rfl⟩ := mem_image.mp hu
      exact dis i hq
    have inj : Function.Injective f := fun _ _ h => Nat.succ.inj (inc.injective h)
    unfold L invAb
    rw [prod_union sj,prod_image inj.injOn]
    push_cast
    rw [mul_assoc,← prod_mul_distrib]
    have one (i : ℕ) (_ : i ∈ range n) :
        (ratio (f i) : ℝ) * (((p (i+1) : ℝ)+1)/p (i+1)) = 1 := by
      have pos : (0:ℝ) < p (i+1) := by exact_mod_cast (hp (i+1)).pos
      unfold ratio f
      push_cast
      field_simp
    rw [prod_eq_one one,mul_one]
  have const : Tendsto (fun _ : ℕ => (invAb F:ℝ)) atTop (𝓝 ((z:ℝ)*x)) :=
    (cv.mul lim).congr' (Eventually.of_forall eq)
  have val : (z:ℝ)*x = invAb F := tendsto_nhds_unique const tendsto_const_nhds
  have pos : (0:ℝ) < z := by exact_mod_cast C.positive
  apply irr
  refine ⟨invAb F / z,?_⟩
  push_cast
  exact (div_eq_iff pos.ne').mpr (by rw [mul_comm,val])

theorem failure_infinite_tail (fail : ¬ H3) :
    ∃ e W, Eligible e ∧ LimitCore e W ∧ Set.Infinite {p | W p = true} ∧ ¬ OneTail W := by
  obtain ⟨e,W,h,C⟩ := failure_core fail
  exact ⟨e,W,h,C,C.as_tail.infinite,C.as_tail.no_one_tail⟩

#print axioms RationalTail.no_one_tail
#print axioms failure_infinite_tail
end UnitaryCore

/-!
# Finite obstruction to a single frontier in a binary prime packet

Independent partial result for AaronChapman's #219757. The packet and
endpoint inequalities here use the same prime forest mechanism as the
preceding files, following futurum-dev, VestigeClub and adammcarter.
-/
namespace UnitaryCore
open Finset

private lemma five_skip {K p : ℕ} (pure : p%3 = 1) (form : 3*p = 2^K+5) :
    K%6 = 4 := by
  have : (2:ℕ)^K ≡ 2^(K%6) [MOD 9] := by
    conv_lhs => rw [← Nat.mod_add_div K 6, pow_add, pow_mul]
    have eq : (2:ℕ)^6 ≡ 1 [MOD 9] := by decide
    simpa using (eq.pow (K/6)).mul_left (2^(K%6))
  change 2^K %9 = 2^(K%6) %9 at this
  have residue : 2^(K%6) %9 = 7 := by omega
  have h := Nat.mod_lt K (by decide : 0<6)
  interval_cases z : K%6 <;> first | rfl | norm_num at residue

private lemma one_skip {K p : ℕ} (pure : p%3 = 1) (form : 3*p = 2^K+1) :
    K%6 = 1 := by
  have : (2:ℕ)^K ≡ 2^(K%6) [MOD 9] := by
    conv_lhs => rw [← Nat.mod_add_div K 6, pow_add, pow_mul]
    have eq : (2:ℕ)^6 ≡ 1 [MOD 9] := by decide
    simpa using (eq.pow (K/6)).mul_left (2^(K%6))
  change 2^K %9 = 2^(K%6) %9 at this
  have residue : 2^(K%6) %9 = 2 := by omega
  have h := Nat.mod_lt K (by decide : 0<6)
  interval_cases z : K%6 <;> first | rfl | norm_num at residue

private lemma nt3 {n : ℕ} (pr : n.Prime) (big : 3 < n) : ¬ 3 ∣ n :=
  fun d => big.ne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pr).mp d)

private lemma gap_arithmetic {r K p : ℕ} {δ : ℚ}
    (hr : r.Prime) (kr : K < r) (hk : 5 ≤ K)
    (hp : p.Prime) (big : 3 < p) (pure : p%3 = 1)
    (dpos : 0 ≤ δ)
    (df : δ * (3*p) = 3*(p:ℚ) - 2^K - 1/2^(r-K))
    (tail : ∀ m : ℕ,
      (∀ u : ℕ, u.Prime → 3 ≤ u → p < 2^u → (1:ℚ)/2^u ≤ δ → m ≤ u) →
      δ ≤ (if (1:ℚ)/(2*p) ≤ δ then 1/(p:ℚ) else 1/(4*(p:ℚ))) + 8/(3*2^m)) :
    False := by
  have pp : (0:ℚ) < p := by positivity
  have pw : (0:ℚ) < 2^K := by positivity
  have large : (32:ℚ) ≤ 2^K := by
    exact pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) hk
  have eps : (1:ℚ)/2^(r-K) ≤ 1/2 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    exact pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) (show 1 ≤ r-K by omega)
  have lt : 2^K < 3*p := by
    exact_mod_cast (show (2:ℚ)^K < 3*p by
      linarith only [df, mul_nonneg dpos (by positivity : (0:ℚ) ≤ 3*p),
        (show (0:ℚ) < 1/2^(r-K) by positivity)])
  have start (u : ℕ) (up : p < 2^u) : K-1 ≤ u := by
    by_contra! h
    have z : 2^(u+2) ≤ 2^K := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_add] at z
    norm_num at z
    omega
  have weak (m) (hm : ∀ u : ℕ, u.Prime → 3 ≤ u → p < 2^u →
      (1:ℚ)/2^u ≤ δ → m ≤ u) :
      δ * (3*p) * 2^m ≤ 3*2^m + 8*(p:ℚ) := by
    have bound : δ ≤ 1/(p:ℚ) + 8/(3*2^m) := by
      apply (tail m hm).trans
      apply add_le_add_left
      split
      · exact le_rfl
      · exact div_le_div_of_nonneg_left (by norm_num) pp (by linarith)
    field_simp at bound
    linarith only [bound]
  have hi : 3*p < 2^K+11 := by
    have b := weak (K-1) (fun u _ _ up _ => start u up)
    have eq : (2:ℚ)^K = 2^(K-1)*2 := by
      rw [← pow_succ,Nat.sub_add_cancel (by omega : 1≤K)]
    by_contra! fail
    have lo : (2:ℚ)^K+11 ≤ 3*p := by exact_mod_cast fail
    have l : δ * (3*p) ≥ 21/2 := by linarith only [df,lo,eps]
    have b' : δ * (3*p) * 2^K ≤ 3*2^K + 16*(p:ℚ) := by
      rw [eq]; linarith only [b]
    have m : δ * (3*p) * 2^K ≥ 21/2 * 2^K :=
      mul_le_mul_of_nonneg_right l pw.le
    have bound := mul_le_mul_of_nonneg_left large (sub_nonneg.mpr l)
    linarith only [m,b',df,eps,large,bound]
  have odd := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have two : 2 ∣ 2^K := dvd_pow_self _ (by omega)
  have n3 : ¬ 3 ∣ 2^K := Nat.prime_three.coprime_iff_not_dvd.mp
    ((by decide : Nat.Coprime 3 2).pow_right _)
  have cases : 3*p=2^K+1 ∨ 3*p=2^K+5 ∨ 3*p=2^K+7 := by omega
  rcases cases with a|a|a
  · have k1 := one_skip pure a
    have ne := nt3 hr (by omega)
    have es : (1:ℚ)/2^(r-K) ≤ 1/16 := by
      apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      have oddr := Nat.odd_iff.mp (hr.odd_of_ne_two (by omega))
      exact pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) (show 4 ≤ r-K by
        by_contra! z
        exact ne ⟨2*(K/6)+1,by omega⟩)
    have aq : 3*(p:ℚ)=2^K+1 := by exact_mod_cast a
    have below : δ < 1/(2*(p:ℚ)) := by
      rw [lt_div_iff₀ (by positivity)]
      linarith only [df,aq,(show (0:ℚ) < 1/2^(r-K) by positivity)]
    have no : δ < 1/(2:ℚ)^K := by
      rw [lt_div_iff₀ pw]
      have z : δ * 2^K ≤ δ * (3*p) :=
        mul_le_mul_of_nonneg_left (le_of_lt (by exact_mod_cast lt)) dpos
      linarith only [z,df,aq,(show (0:ℚ) < 1/2^(r-K) by positivity)]
    have b := tail (K+4) (by
      intro u pr lu up du
      have uu := Nat.odd_iff.mp (pr.odd_of_ne_two (by omega))
      have lk := start u up
      have n := nt3 pr (by omega)
      have neq : u ≠ K := by rintro rfl; exact no.not_ge du
      by_contra! z
      exact n ⟨2*(K/6)+1,by omega⟩)
    rw [if_neg below.not_ge,pow_add] at b
    field_simp at b
    have l : 15/16 ≤ δ*(3*p) := by linarith only [df,aq,es]
    have m := mul_le_mul_of_nonneg_right l pw.le
    linarith only [m,b,aq,large]
  · have k4 := five_skip pure a
    have large : (64:ℚ) ≤ 2^K := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) (show 6 ≤ K by omega)
    have b := weak (K+1) (by
      intro u pr lu up _
      have uu := Nat.odd_iff.mp (pr.odd_of_ne_two (by omega))
      have lk := start u up
      have n := nt3 pr (by omega)
      by_contra! z
      exact n ⟨2*(K/6)+1,by omega⟩)
    rw [pow_succ] at b
    have aq : 3*(p:ℚ)=2^K+5 := by exact_mod_cast a
    have l : 9/2 ≤ δ*(3*p) := by linarith only [df,aq,eps]
    have m := mul_le_mul_of_nonneg_right l pw.le
    linarith only [b,m,aq,large]
  · have k1 : Odd K := by
      by_contra h
      obtain ⟨u,eq⟩ := Nat.not_odd_iff_even.mp h
      have c : 2^K ≡ 1 [MOD 3] := by
        rw [eq,← two_mul,pow_mul]
        simpa using (show (2:ℕ)^2 ≡ 1 [MOD 3] by decide).pow u
      change 2^K%3=1%3 at c
      omega
    have b := weak K (by
      intro u pr lu up _
      have uu := Nat.odd_iff.mp (pr.odd_of_ne_two (by omega))
      have lk := start u up
      have ko := Nat.odd_iff.mp k1
      omega)
    have aq : 3*(p:ℚ)=2^K+7 := by exact_mod_cast a
    have l : 13/2 ≤ δ*(3*p) := by linarith only [df,aq,eps]
    have m := mul_le_mul_of_nonneg_right l pw.le
    linarith only [b,m,aq,large]

/-- The subset version of Packet.endpoint_prod in Potential.lean. -/
private lemma Packet.partial_endpoint_prod {x k j : ℕ} {S T : Finset ℕ} (H : Packet x k j T)
    (subT : S ⊆ T) :
    (∏ p ∈ tips S, endpoint p) ≤ invAb S := by
  classical
  let N := S \ tips S
  have ns : N ⊆ S := Finset.sdiff_subset
  have ts : tips S ⊆ S := Finset.filter_subset _ _
  have child : ∀ q ∈ N, ∃ p, p ∈ S ∧ p ∣ 1+q := by
    intro q hq
    have ne : (kids S q).card ≠ 0 := fun he =>
      (mem_sdiff.mp hq).2 (mem_filter.mpr ⟨ns hq,he⟩)
    obtain ⟨p,hp⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero ne)
    exact ⟨p,mem_filter.mp hp⟩
  choose! f hf using child
  have fi : Set.InjOn f ↑N := by
    intro q hq r hr e
    have d := (hf q hq).2
    rw [e] at d
    exact H.one_parent (subT (hf r hr).1) (subT (ns hq)) (subT (ns hr)) d (hf r hr).2
  have sub : N.image f ⊆ S := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    exact (hf q hq).1
  have main : (∏ p ∈ S, weight p) ≤ ∏ q ∈ N, endpoint q := by
    apply le_trans (Finset.prod_le_prod_of_subset_of_le_one sub
      (fun p hp => (weight_pos (H.big p (subT hp))).le) (fun p hp _ => weight_le (H.big p (subT hp))))
    rw [Finset.prod_image fi]
    exact Finset.prod_le_prod (fun q hq => (weight_pos (H.big _ (subT (hf q hq).1))).le)
      (fun q hq => H.edge_weight (subT (hf q hq).1) (subT (ns hq)) (hf q hq).2)
  have pos : (0:ℚ) < ∏ p ∈ S, weight p :=
    Finset.prod_pos (fun p hp => weight_pos (H.big p (subT hp)))
  apply le_of_mul_le_mul_left _ pos
  calc
    _ ≤ (∏ q ∈ N, endpoint q) * ∏ p ∈ tips S, endpoint p := by
      apply mul_le_mul_of_nonneg_right main
      apply Finset.prod_nonneg
      intro p hp
      have b := H.big p (subT (ts hp))
      rw [endpoint_eq b]
      exact mul_nonneg (weight_pos b).le (ratio_pos b).le
    _ = ∏ p ∈ S, endpoint p := Finset.prod_sdiff ts
    _ = _ := by
      unfold invAb
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl (fun p hp => endpoint_eq (H.big p (subT hp)))

private lemma Packet.partial_endpoint_sum {x k j : ℕ} {S T : Finset ℕ} (H : Packet x k j T)
    (subT : S ⊆ T) :
    1 - (∑ p ∈ tips S, (2:ℚ)/((p:ℚ)+1)) ≤ invAb S := by
  apply le_trans _ (H.partial_endpoint_prod subT)
  apply product_union (fun p : ℕ => (2:ℚ)/(p+1)) (fun p _ => by positivity)
  intro p hp
  have h : (3:ℚ) < p := by exact_mod_cast H.big p (subT (mem_filter.mp hp).1)
  exact (div_le_iff₀ (by positivity)).mpr (by linarith)

private lemma partial_ratio {x k j q : ℕ} {S T : Finset ℕ} (H : Packet x k j S)
    (sub : T ⊆ S) (hq : q ∈ T) : (1:ℚ)/(q+1) ≤ 1-invAb T := by
  have hi : invAb T ≤ ratio q := by
    simpa [invAb] using (Finset.prod_le_prod_of_subset_of_le_one (f := ratio)
      (singleton_subset_iff.mpr hq) (fun p hp => (ratio_pos (H.big p (sub hp))).le)
      (fun _ _ _ => ratio_le _))
  have eq : (1:ℚ)/(q+1) + ratio q = 1 := by
    unfold ratio
    field_simp
    ring
  linarith only [hi,eq]

private lemma edge_tip {p q : ℕ} {δ : ℚ} (hp : p.Prime) (bp : 3 < p)
    (pure : p%3 = 1) (hq : q.Prime) (bq : 3 < q) (free : ¬ 3 ∣ 1+q)
    (dvd : p ∣ 1+q) (bound : (1:ℚ)/(q+1) ≤ δ) :
    (2:ℚ)/(q+1) ≤ (if (1:ℚ)/(2*p) ≤ δ then 1/(p:ℚ) else 1/(4*(p:ℚ))) := by
  have qo := Nat.odd_iff.mp (hq.odd_of_ne_two (by omega))
  have c := Nat.coprime_two_left.mpr (hp.odd_of_ne_two (by omega))
  have dv := c.mul_dvd_of_dvd_of_dvd (by omega : 2 ∣ 1+q) dvd
  have le := Nat.le_of_dvd (by omega : 0 < 1+q) dv
  split
  · rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact_mod_cast (show 2*p ≤ q+1 by omega)
  · rename_i no
    have ne : 1+q ≠ 2*p := by
      intro eq
      have he : (q:ℚ)+1 = 2*p := by exact_mod_cast (show q+1 = 2*p by omega)
      rw [he] at bound
      exact no bound
    have qn := nt3 hq bq
    have lt : 8*p ≤ 1+q := by
      obtain ⟨k,ek⟩ := dv
      by_contra! low
      have kk : k < 4 := by
        by_contra! high
        have z := Nat.mul_le_mul_left (2*p) high
        omega
      interval_cases k <;> norm_num at ek <;> omega
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    have e : (8:ℚ)*p ≤ q+1 := by exact_mod_cast (show 8*p ≤ q+1 by omega)
    linarith only [e]

private lemma Packet.single_tail {x k j p : ℕ} {S T : Finset ℕ} (H : Packet x k j S)
    (sub : T ⊆ S) (mem : p ∈ S) (pure : p%3 = 1)
    (large : ∀ q ∈ T, p < q) (free : ∀ q ∈ T, ¬ 3 ∣ 1+q)
    (cross : ∀ q ∈ T, ∀ r ∈ S, r ∣ 1+q → r = p ∨ r ∈ T)
    (m : ℕ)
    (hm : ∀ u : ℕ, u.Prime → 3 ≤ u → p < 2^u → (1:ℚ)/2^u ≤ 1-invAb T → m ≤ u) :
    1-invAb T ≤ (if (1:ℚ)/(2*p) ≤ 1-invAb T then 1/(p:ℚ) else 1/(4*(p:ℚ))) +
      8/(3*2^m) := by
  classical
  let E := (tips T).filter (fun q => p ∣ 1+q)
  let F := tips T \ E
  have ep : E ⊆ tips T := filter_subset _ _
  have tp : tips T ⊆ T := filter_subset _ _
  have ee (q) (hq : q ∈ E) : p ∣ 1+q := (mem_filter.mp hq).2
  have edge : (∑ q ∈ E, (2:ℚ)/((q:ℚ)+1)) ≤
      (if (1:ℚ)/(2*p) ≤ 1-invAb T then 1/(p:ℚ) else 1/(4*(p:ℚ))) := by
    by_cases ne : E.Nonempty
    · obtain ⟨q,hq⟩ := ne
      have qm := tp (ep hq)
      have eq : E = {q} := by
        apply eq_singleton_iff_unique_mem.mpr
        exact ⟨hq,fun r hr => H.one_parent mem (sub (tp (ep hr))) (sub qm) (ee _ hr) (ee _ hq)⟩
      rw [eq,sum_singleton]
      exact edge_tip (H.prime p mem) (H.big p mem) pure (H.prime q (sub qm))
        (H.big q (sub qm)) (free q qm) (ee _ hq) (partial_ratio H sub qm)
    · rw [not_nonempty_iff_eq_empty.mp ne,sum_empty]
      split <;> positivity
  have form (q) (hq : q ∈ F) : ∃ u : ℕ, Odd u ∧ m ≤ u ∧ 1+q = 2^u := by
    obtain ⟨ht,notE⟩ := mem_sdiff.mp hq
    have qm := tp ht
    have q3 := H.big q (sub qm)
    have power : ordCompl[2] (1+q) = 1 := by
      by_contra ne
      obtain ⟨r,pr,d⟩ := Nat.exists_prime_and_dvd ne
      have dq := d.trans (Nat.ordCompl_dvd (1+q) 2)
      have n2 : r ≠ 2 := by
        rintro rfl
        exact Nat.not_dvd_ordCompl (n := 1+q) (by decide) (by omega) d
      have n3 : r ≠ 3 := by rintro rfl; exact free q qm dq
      have rs := H.closed (sub qm) pr (by have := pr.two_le; omega) dq
      rcases cross q qm r rs dq with e|rt
      · exact notE (mem_filter.mpr ⟨ht,e ▸ dq⟩)
      · have hin : r ∈ kids T q := mem_filter.mpr ⟨rt,dq⟩
        rw [card_eq_zero.mp (mem_filter.mp ht).2] at hin
        simp at hin
    let u := (1+q).factorization 2
    have eq : 2^u = 1+q := by
      simpa only [power, Nat.mul_one] using Nat.ordProj_mul_ordCompl_eq_self (1+q) 2
    have pm : u.Prime := by
      have ne : q = mersenne u := by unfold mersenne; omega
      exact Nat.Prime.of_mersenne (ne ▸ H.prime q (sub qm))
    have ne : u ≠ 2 := by intro eu; rw [eu,show 2^2 = (4:ℕ) by decide] at eq; omega
    have odd := pm.odd_of_ne_two ne
    have lo := partial_ratio H sub qm
    have qe : (q:ℚ)+1 = 2^u := by exact_mod_cast (show q+1 = 2^u by omega)
    rw [qe] at lo
    exact ⟨u,odd,hm u pm (by have := pm.two_le; omega)
      (by have := large q qm; omega) lo,eq.symm⟩
  have tt := quarter_tail F (2^m) (by positivity) (by
    intro q hq
    obtain ⟨u,_,lo,eq⟩ := form q hq
    rw [eq]
    exact Nat.pow_le_pow_right (by decide) lo) (by
    intro q hq r hr qr
    obtain ⟨u,ou,_,eu⟩ := form q hq
    obtain ⟨v,ov,_,ev⟩ := form r hr
    have uv : u<v := by
      by_contra! vu
      have := Nat.pow_le_pow_right (by decide : 0<2) vu
      omega
    have := Nat.odd_iff.mp ou
    have vv := Nat.odd_iff.mp ov
    rw [eu,ev,show (4:ℕ)*2^u = 2^(u+2) by ring]
    exact Nat.pow_le_pow_right (by decide) (by omega))
  push_cast at tt
  have tot := H.partial_endpoint_sum sub
  rw [← sum_sdiff ep] at tot
  change 1 - ((∑ q ∈ F, (2:ℚ)/((q:ℚ)+1)) + _) ≤ invAb T at tot
  linarith only [edge,tt,tot]

private lemma Packet.frontier_balance {x k j p u v : ℕ} {S T : Finset ℕ}
    (H : Packet x k j S) (sub : T ⊆ S) (index : k = u+v)
    (front : p * (∏ q ∈ S \ T, (1+q)) = 2^u * 3^j * (∏ q ∈ S \ T, q)) :
    x * (∏ q ∈ T, (1+q)) = p * 2^v * (∏ q ∈ T, q) := by
  have pos : 0 < 2^u * 3^j * (∏ q ∈ S \ T, q) :=
    Nat.mul_pos (by positivity) (prod_pos (fun q hq =>
      (H.prime q (mem_sdiff.mp hq).1).pos))
  apply Nat.eq_of_mul_eq_mul_left pos
  calc
    _ = p * (x * (∏ q ∈ S, (1+q))) := by
      rw [← front,← prod_sdiff sub (f := fun q => 1+q)]
      ring
    _ = _ := by
      rw [H.eqn,index,pow_add,← prod_sdiff sub (f := fun q => q)]
      ring

private lemma Packet.seven_cut {x k j u : ℕ} {S T : Finset ℕ}
    (H : Packet x k j S) (lev : 1 ≤ j)
    (front : 7 * (∏ q ∈ S \ T, (1+q)) = 2^u * 3^j * (∏ q ∈ S \ T, q)) :
    False := by
  have bad : 3 ∣ 7 * (∏ q ∈ S \ T, (1+q)) := by
    rw [front]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self _ (by omega : j ≠ 0)) _) _
  have d := (Nat.prime_three.dvd_mul.mp bad).resolve_left (by decide)
  obtain ⟨q,hq,dq⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff (fun n => 1+n)).mp d
  let V := (S \ T).erase 7
  have ne : V.Nonempty := ⟨q,mem_erase.mpr ⟨by omega,hq⟩⟩
  let m := V.max' ne
  have hm : m ∈ V := max'_mem V ne
  have ms := (mem_sdiff.mp (mem_erase.mp hm).2).1
  have pm := H.prime m ms
  have bm := H.big m ms
  have nd : ¬ m ∣ 7 := fun e => (mem_erase.mp hm).1
    ((Nat.prime_dvd_prime_iff_eq pm (by decide)).mp e)
  have dm : m ∣ 7 * (∏ q ∈ S \ T, (1+q)) := by
    rw [front]
    exact dvd_mul_of_dvd_right (dvd_prod_of_mem (fun n => n) (mem_erase.mp hm).2) _
  obtain ⟨t,ht,dt⟩ := (pm.prime.dvd_finsetProd_iff (fun n => 1+n)).mp
    ((pm.dvd_mul.mp dm).resolve_left nd)
  have ts := (mem_sdiff.mp ht).1
  have tn : t ≠ 7 := by
    intro eq
    rw [eq] at dt
    have : m ∣ 2 := pm.dvd_of_dvd_pow (show m ∣ 2^3 from dt)
    have := Nat.le_of_dvd (by decide : 0<2) this
    omega
  have tm : t ≤ m := le_max' V t (mem_erase.mpr ⟨tn,ht⟩)
  have ot := Nat.odd_iff.mp ((H.prime t ts).odd_of_ne_two (by have := H.big t ts; omega))
  have dv := (Nat.coprime_two_left.mpr (pm.odd_of_ne_two (by omega))).mul_dvd_of_dvd_of_dvd
    (by omega : 2 ∣ 1+t) dt
  have := Nat.le_of_dvd (by omega : 0 < 1+t) dv
  omega

private lemma Packet.cut_spends_two {x k j p u : ℕ} {S T : Finset ℕ}
    (H : Packet x k j S) (sub : T ⊆ S) (mem : p ∈ S) (ne : T.Nonempty)
    (front : p * (∏ q ∈ S \ T, (1+q)) = 2^u * 3^j * (∏ q ∈ S \ T, q)) :
    u < k := by
  by_contra! low
  have pos : 0 < 2^k * 3^j * (∏ q ∈ S \ T, q) :=
    Nat.mul_pos (by positivity) (prod_pos (fun q hq =>
      (H.prime q (mem_sdiff.mp hq).1).pos))
  have eq : x * 2^(u-k) * (∏ q ∈ T, (1+q)) = p * (∏ q ∈ T, q) := by
    apply Nat.eq_of_mul_eq_mul_left pos
    calc
      _ = x * (2^k * 2^(u-k) * 3^j * (∏ q ∈ S \ T, q)) * (∏ q ∈ T, (1+q)) := by ring
      _ = p * (x * (∏ q ∈ S, (1+q))) := by
        rw [← pow_add,Nat.add_sub_of_le low,← front,← prod_sdiff sub (f := fun q => 1+q)]
        ring
      _ = _ := by
        rw [H.eqn,← prod_sdiff sub (f := fun q => q)]
        ring
  obtain ⟨q,hq⟩ := ne
  have odd (n) (hn : n ∈ S) := (H.prime n hn).odd_of_ne_two (by have := H.big n hn; omega)
  have oq := Nat.odd_iff.mp (odd q (sub hq))
  have bad : 2 ∣ p * (∏ q ∈ T, q) := by
    rw [← eq]
    exact dvd_mul_of_dvd_right ((show 2 ∣ 1+q by omega).trans
      (dvd_prod_of_mem (fun n => 1+n) hq)) _
  have c : Nat.Coprime 2 (∏ q ∈ T, q) :=
    Nat.coprime_prod_right_iff.mpr (fun q hq => Nat.coprime_two_left.mpr (odd q (sub hq)))
  exact Nat.prime_two.coprime_iff_not_dvd.mp ((Nat.coprime_two_left.mpr
    (odd p mem)).mul_right c) bad

/-- A prime packet of source (1+2^r)/3 has no proper prefix that has
spent all of its factors of three and leaves exactly one unmatched prime
p ≡ 1 mod 3, provided all unseen vertices exceed p. The prefix equation
is the algebraic meaning of this cut. There are no size or degree
restrictions on the packet and there is no asymptotic assumption. -/
theorem Packet.no_singleton_cut {x k j p u r : ℕ} {S T : Finset ℕ}
    (H : Packet x k j S) (source : 3*x = 1+2^r) (hr : r.Prime)
    (sub : T ⊆ S) (ne : T.Nonempty) (mem : p ∈ S) (pure : p%3 = 1)
    (large : ∀ q ∈ T, p < q)
    (front : p * (∏ q ∈ S \ T, (1+q)) = 2^u * 3^j * (∏ q ∈ S \ T, q)) :
    False := by
  have dx : x ∣ 1+2^r := source ▸ dvd_mul_left x 3
  have four : 4 ∣ 2^r := pow_dvd_pow (2:ℕ) hr.two_le
  have lev := H.squarefree_cost dx (by omega)
  have n7 : p ≠ 7 := by
    intro he
    rw [he] at front
    exact H.seven_cut lev front
  have hp := H.prime p mem
  have bp := H.big p mem
  have odd := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have p13 : 13 ≤ p := by omega
  have uk := H.cut_spends_two sub mem ne front
  let v := k-u
  have vp : 0 < v := Nat.sub_pos_of_lt uk
  have index : k = u+v := (Nat.add_sub_of_le uk.le).symm
  have eq := H.frontier_balance sub index front
  have dvd (q) (hq : q ∈ T) : 1+q ∣ p * 2^v * (∏ t ∈ T, t) := by
    rw [← eq]
    exact dvd_mul_of_dvd_right (dvd_prod_of_mem (fun t => 1+t) hq) _
  have free (q) (hq : q ∈ T) : ¬ 3 ∣ 1+q := by
    intro d
    have cp : Nat.Coprime 3 p := (Nat.coprime_primes Nat.prime_three hp).mpr bp.ne
    have ct : Nat.Coprime 3 (∏ t ∈ T, t) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro t ht
      exact (Nat.coprime_primes Nat.prime_three (H.prime t (sub ht))).mpr
        (H.big t (sub ht)).ne
    exact Nat.prime_three.coprime_iff_not_dvd.mp
      ((cp.mul_right ((by decide : Nat.Coprime 3 2).pow_right v)).mul_right ct)
      (d.trans (dvd q hq))
  have cross (q) (hq : q ∈ T) (z) (hz : z ∈ S) (d : z ∣ 1+q) : z = p ∨ z ∈ T := by
    have pr := H.prime z hz
    have big := H.big z hz
    rcases pr.dvd_mul.mp (d.trans (dvd q hq)) with a|b
    · rcases pr.dvd_mul.mp a with c|c
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq pr hp).mp c)
      · have := Nat.le_of_dvd (show 0<2 by decide) (pr.dvd_of_dvd_pow c)
        omega
    · obtain ⟨t,ht,dt⟩ := (pr.prime.dvd_finsetProd_iff (fun n : ℕ => n)).mp b
      exact Or.inr ((Nat.prime_dvd_prime_iff_eq pr (H.prime t (sub ht))).mp dt ▸ ht)

  have balance : invAb T * (3*p) * 2^v = 1+(2:ℚ)^r := by
    have a : (x:ℚ) * (∏ t ∈ T, (1+(t:ℚ))) =
        p*2^v*(∏ t ∈ T, (t:ℚ)) := by
      have hc := congrArg (fun n : ℕ => (n : ℚ)) eq
      push_cast at hc
      exact hc
    have b : (0:ℚ) < ∏ t ∈ T, ((t:ℚ)+1) := prod_pos (fun t ht => by positivity)
    have c : (3:ℚ)*x = 1+2^r := by exact_mod_cast source
    simp_rw [add_comm (1:ℚ)] at a
    unfold invAb ratio
    rw [prod_div_distrib]
    field_simp
    linear_combination (3:ℚ) * (-a) +
      (∏ t ∈ T, ((t:ℚ)+1)) * c
  have c5 := H.single_tail sub mem pure large free cross 5 (by
    intro z pr zz higher _
    have := Nat.odd_iff.mp (pr.odd_of_ne_two (by omega))
    by_contra! fail
    obtain rfl : z = 3 := by omega
    norm_num at higher
    omega)
  have pp : (0:ℚ) < p := by positivity
  have c6 : 1-invAb T ≤ 1/(p:ℚ)+8/(3*2^5) := by
    apply c5.trans
    apply add_le_add_left
    split
    · exact le_rfl
    · exact div_le_div_of_nonneg_left (by norm_num) pp (by linarith)
  have low : 17 < invAb T * (3*p) := by
    field_simp at c6
    linarith only [c6,(show (13:ℚ) ≤ p by exact_mod_cast p13)]
  have rv : v+5 ≤ r := by
    by_contra! h
    have hi : (2:ℚ)^r ≤ 2^(v+4) := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [pow_add] at hi
    have ch := mul_lt_mul_of_pos_right low (by positivity : (0:ℚ)<2^v)
    linarith only [hi,ch,balance,one_le_pow₀ (by norm_num : (1:ℚ) ≤ 2) (n:=v)]
  let K := r-v
  have kr : K < r := by dsimp [K]; omega
  have hk : 5 ≤ K := by dsimp [K]; omega
  have inv : invAb T * (3*p) = (2:ℚ)^K + 1/2^(r-K) := by
    rw [show r-K = v by dsimp [K]; omega]
    apply mul_right_cancel₀ (show (2:ℚ)^v ≠ 0 by positivity)
    rw [balance,add_mul,div_mul_cancel₀ _ (by positivity : (2:ℚ)^v ≠ 0),
      ← pow_add,show K+v = r by dsimp [K]; omega,add_comm]
  have dpos : 0 ≤ 1-invAb T := sub_nonneg.mpr
    (prod_le_one (fun q hq => (ratio_pos (H.big q (sub hq))).le) (fun _ _ => ratio_le _))
  exact gap_arithmetic hr kr hk hp bp pure dpos (by linarith only [inv])
    (H.single_tail sub mem pure large free cross)

/-- The residue condition cannot be dropped. The example is a binary packet
and makes no assertion about satisfying all hypotheses of H3. -/
theorem singleton_two_example :
    ∃ (x k j p u r K : ℕ) (S T : Finset ℕ),
    Packet x k j S ∧ 3*x = 1+2^r ∧ r.Prime ∧ T ⊆ S ∧ T.Nonempty ∧ p ∈ S ∧ p%3 = 2 ∧
    (∀ q ∈ T, p < q) ∧ 10 ≤ K ∧ K < r ∧ k = u+(r-K) ∧
    p * (∏ q ∈ S \ T, (1+q)) = 2^u * 3^j * (∏ q ∈ S \ T, q) := by
  refine ⟨2731,7,3,683,5,13,11,{5,19,683,2731},{2731},?_,?_⟩
  · constructor
    · intro p hp
      simp only [mem_insert,mem_singleton] at hp
      rcases hp with rfl|rfl|rfl|rfl <;> norm_num
    · intro p hp
      simp only [mem_insert,mem_singleton] at hp
      omega
    · norm_num [prod_insert]
  · norm_num [prod_insert,sdiff_singleton_eq_erase,erase_insert_of_ne]

#print axioms Packet.no_singleton_cut
#print axioms singleton_two_example
end UnitaryCore

/-!
# Large prime divisors of the binary exponent in Erdős 1052

For AaronChapman's H3 (#219757). The divisor-count bound forces a
large prime factor of a sufficiently large a, uniformly over the
support. The order test then puts every prime above 3 dividing
the corresponding binary seed above that factor.
-/

namespace UnitaryCore
open Finset

/-- Removing one prime factor strictly decreases the divisor count.
If all prime factors are at most n this bounds a by n^τ(a). -/
lemma smooth_le_pow_tau {a n : ℕ} (ha : 0 < a) (hn : 1 ≤ n)
    (smooth : ∀ p : ℕ, p.Prime → p ∣ a → p ≤ n) :
    a ≤ n^a.divisors.card := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    by_cases one : a = 1
    · rw [one]
      exact Nat.one_le_pow _ _ hn
    obtain ⟨p,pr,dp⟩ := Nat.exists_prime_and_dvd one
    obtain ⟨b,eq⟩ := dp
    have db : b ∣ a := eq ▸ dvd_mul_left b p
    have bp := Nat.pos_of_dvd_of_pos db ha
    have ba : b < a := by
      calc b = 1*b := (one_mul b).symm
           _ < p*b := Nat.mul_lt_mul_of_pos_right pr.one_lt bp
           _ = a := eq.symm
    have tau : b.divisors.card < a.divisors.card := by
      apply card_lt_card
      refine ⟨Nat.divisors_subset_of_dvd ha.ne' db, ?_⟩
      intro rev
      have mem : a ∈ a.divisors := Nat.mem_divisors.mpr ⟨dvd_refl a,ha.ne'⟩
      exact ba.not_ge (Nat.divisor_le (rev mem))
    have pb := smooth p pr (eq ▸ dvd_mul_right p b)
    have bb := ih b ba bp (fun q hq dq => smooth q hq (dq.trans db))
    calc
      a = p*b := eq
      _ ≤ n * n^b.divisors.card := Nat.mul_le_mul pb bb
      _ = n^(b.divisors.card+1) := (pow_succ' _ _).symm
      _ ≤ n^a.divisors.card := Nat.pow_le_pow_right hn tau

/-- For fixed e the largest prime factor of a tends to infinity with a. -/
theorem Forest.large_prime {e a n : ℕ} {S : Finset ℕ} (H : Forest e a S)
    (he : 0 < e) (ev : Even e) (ha : Odd a) (hn : 1 ≤ n) (large : n^e < a) :
    ∃ r : ℕ, r.Prime ∧ r ∣ a ∧ n < r := by
  by_contra! smooth
  have bound := H.divisor_bound he ev ha
  have tau : a.divisors.card ≤ e := by omega
  exact large.not_ge ((smooth_le_pow_tau ha.pos hn smooth).trans (Nat.pow_le_pow_right hn tau))

/-- A prime above 3 dividing 1+2^r for prime r exceeds r. -/
theorem packet_root_moves {r p : ℕ} (hr : r.Prime) (pr : p.Prime) (big : 3 < p)
    (dv : p ∣ 1+2^r) : r < p := by
  by_cases two : r = 2
  · omega
  have div := (order_test (hr.odd_of_ne_two two) p).mpr dv
  have eq : idx p = r := by
    rcases (Nat.dvd_prime hr).mp div with one|eq
    · have d := (order_test odd_one p).mp (dvd_of_eq one)
      have le := Nat.le_of_dvd (by decide : 0 < 1+2^1) d
      omega
    · exact eq
  let : Fact p.Prime := ⟨pr⟩
  have nz : -(2 : ZMod p) ≠ 0 := by
    apply neg_ne_zero.mpr
    intro z
    have d := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using z)
    exact big.not_ge ((Nat.le_of_dvd (by decide : 0 < 2) d).trans (by decide))
  have h : idx p ∣ p-1 := ZMod.orderOf_dvd_card_sub_one nz
  have le := Nat.le_of_dvd (by omega : 0 < p-1) h
  omega

#print axioms Forest.large_prime
#print axioms packet_root_moves

end UnitaryCore

/-!
# A dyadic obstruction forced by a moving prime divisor
For a fixed e, unbounded binary exponents force arbitrarily large
prime divisors r. Split off the source 1+2^r. Its dyadic shift and
three-adic cost lie in a finite box independent of r.
-/
namespace UnitaryCore
open Finset
structure Moving (e j h r : ℕ) (T : Finset ℕ) : Prop where
  prime : r.Prime
  odd : Odd r
  hp : h ≤ r
  cost : 0 < j ∧ j < e
  shift : (2:ℕ)^h < 3^j ∧ 3^j < 2^(h+1)
  packet : Packet (1+2^r) (r-h) j T
  size : ∀ n, (cut T n).card ≤ (n+1)*(e+n+1)
  ambient : ∃ a S, Forest e a S ∧ T ⊆ S

lemma Forest.shift_exists {e a r : ℕ} {S : Finset ℕ} (H : Forest e a S)
    (ha : Odd a) (he : 0 < e) (ev : Even e)
    (hr : r.Prime) (ra : r ∣ a) (big : 2*e+2 ≤ r) :
    ∃ j h T, Moving e j h r T := by
  have dv := nested_seed ha ra
  obtain ⟨x,hx⟩ := dv
  obtain ⟨B,U,sub,_,_,_,i,l,ik,lj,A,Q⟩ := H.whole.split
  have lc := Q.ternary_cost he ev
  have lt : l < e := by omega
  have maxab : abundance (1+2^a) i l < 2 := by
    have join := A.abundance_mul Q ik lj
    linarith only [join,Q.abundance_one,H.abundance_lt]
  rw [hx] at A maxab
  obtain ⟨T,V,st,_,_,_,k,j,ki,jl,P,R⟩ := A.split
  have hi : abundance (1+2^r) k j < 2 := by
    have join := P.abundance_mul R ki jl
    linarith only [join,R.abundance_one,maxab]
  have rOdd := ha.of_dvd_nat ra
  have jp := P.source3 (show 3 ∣ 1+2^r by simpa using nested_seed rOdd (one_dvd r))
  have le := P.abundance_one
  have up : (2:ℕ)^k*3^j < 2*(1+2^r) := by
    rw [abundance,div_lt_iff₀ (by positivity)] at hi
    exact_mod_cast hi
  have low : 1+2^r ≤ (2:ℕ)^k*3^j := by
    rw [abundance,one_le_div (by positivity)] at le
    exact_mod_cast le
  have kr : k ≤ r := by
    by_contra! g
    have u : (2:ℕ)^(r+1) ≤ 2^k := Nat.pow_le_pow_right (by decide) g
    have three : 3 ≤ (3:ℕ)^j := Nat.pow_le_pow_right (by decide : 0 < (3:ℕ)) jp
    have h := Nat.mul_le_mul u three
    rw [pow_succ] at h
    have : 0 < (2:ℕ)^r := by positivity
    omega
  have k2 : 2 ≤ k := by
    by_contra! ltk
    have cmp : (3:ℕ)^j ≤ 2^(2*e) := by
      rw [pow_mul]
      exact (Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) j).trans
        (Nat.pow_le_pow_right (by decide) (jl.trans lt.le))
    have h := Nat.mul_le_mul_left (2^k) cmp
    rw [← pow_add] at h
    have lift : (2:ℕ)^(k+2*e) ≤ 2^r := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  let h := r-k
  have id : (2:ℕ)^k*2^h = 2^r := by rw [← pow_add,Nat.add_sub_of_le kr]
  have gap : (2:ℕ)^h < 3^j := by
    by_contra! b
    have := Nat.mul_le_mul_left (2^k) b
    omega
  have top : (3:ℕ)^j < 2^(h+1) := by
    have ne : (3:ℕ)^j ≠ 2^(h+1) := by
      intro eq
      have dv : 3 ∣ 2^(h+1) := eq ▸ dvd_pow_self 3 (by omega : j ≠ 0)
      exact (by decide : ¬3 ∣ (2:ℕ)) (Nat.prime_three.dvd_of_dvd_pow dv)
    by_contra! b
    have hg : (2:ℕ)^(h+1)+1 ≤ 3^j := by omega
    have w := Nat.mul_le_mul_left (2^k) hg
    rw [mul_add,mul_one,pow_succ,← mul_assoc,id] at w
    have a4 : 4 ≤ (2:ℕ)^k := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) k2
    omega
  have sub' : T ⊆ S := st.trans sub
  refine ⟨j,h,T,hr,rOdd,Nat.sub_le _ _,⟨jp,by omega⟩,⟨gap,top⟩,?_,?_,⟨a,S,H,sub'⟩⟩
  · rwa [show r-h=k by unfold h; omega]
  intro n
  exact (card_le_card (filter_subset_filter _ sub')).trans (H.prefix_bound ha n)

lemma Moving.value {e j h r : ℕ} {T : Finset ℕ} (H : Moving e j h r T) :
    invAb T = (2:ℚ)^h/3^j * (1+1/2^r) := by
  rw [H.packet.invAb_eq]
  push_cast
  have p : (2:ℚ)^(r-h)*2^h = 2^r := by rw [← pow_add, Nat.sub_add_cancel H.hp]
  field_simp
  nlinarith only [congrArg (fun q => q*(1+2^r)) p]

lemma Moving.quotient {e j h r : ℕ} {T : Finset ℕ} (H : Moving e j h r T) :
    ∃ x, 3*x = 1+2^r ∧ Packet x (r-h) (j-1) T := by
  have div : 3 ∣ 1+2^r := by
    have hr := H.odd
    simpa using nested_seed hr (one_dvd r)
  obtain ⟨x,hx⟩ := div
  refine ⟨x,hx.symm,H.packet.prime,H.packet.big,?_⟩
  have eq := H.packet.eqn
  rw [hx] at eq
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < (3:ℕ))
  have th : (3:ℕ)^j = 3*3^(j-1) := by
    rw [← pow_succ',Nat.sub_add_cancel H.cost.1]
  rw [th] at eq
  convert eq using 1 <;> ring
#print axioms Forest.shift_exists
#print axioms Moving.value
#print axioms Moving.quotient
end UnitaryCore

/-! Stabilizing the cost and the dyadic shift, then the vertex set. -/
namespace UnitaryCore
open Finset Filter Topology

def Many (e j h : ℕ) := ∀ n : ℕ, ∃ r : ℕ, ∃ T : Finset ℕ, n ≤ r ∧ Moving e j h r T

theorem Huge.many {e : ℕ} (hu : Huge e) (he : 0 < e) (ev : Even e) :
    ∃ j h, Many e j h := by
  let box := (range e) ×ˢ (range (2*e))
  by_contra! no
  have finite (z : ℕ × ℕ) : ∃ n, ∀ r : ℕ, ∀ T : Finset ℕ, n ≤ r → ¬ Moving e z.1 z.2 r T := by
    have := no z.1 z.2
    unfold Many at this
    push Not at this
    exact this
  choose f hf using finite
  let n := box.sup f + 2*e+2
  obtain ⟨a,S,big,ha,H⟩ := hu (n^e+1)
  have n1 : 1 ≤ n := by unfold n; omega
  obtain ⟨r,pr,ra,hi⟩ := H.large_prime he ev ha n1 (by omega : n^e < a)
  obtain ⟨j,h,T,m⟩ := H.shift_exists ha he ev pr ra (by unfold n at hi; omega)
  have hb : h < 2*e := by
    have g : 3^j ≤ (2:ℕ)^(2*e) := by
      rw [pow_mul]
      exact (Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) j).trans
        (Nat.pow_le_pow_right (by decide) m.cost.2.le)
    by_contra! l
    exact not_lt.mpr (g.trans (Nat.pow_le_pow_right (by decide) l)) m.shift.1
  have mem : (j,h) ∈ box := mem_product.mpr ⟨mem_range.mpr m.cost.2,mem_range.mpr hb⟩
  have ff := Finset.le_sup (f:=f) mem
  exact hf (j,h) r T (by unfold n at hi; omega) m

def Transit (e j h : ℕ) (W : ℕ → Bool) : Prop :=
  ∀ n, ∃ r T, n ≤ r ∧ Moving e j h r T ∧ cut T n = initial W n

theorem Many.stable {e j h : ℕ} (m : Many e j h) : ∃ W, Transit e j h W := by
  choose r T spec using m
  let u := fun n p => decide (p ∈ T n)
  obtain ⟨W,φ,mono,cv⟩ := CompactSpace.tendsto_subseq u
  refine ⟨W,fun n => ?_⟩
  have ev : ∀ᶠ k in atTop, ∀ p ∈ range (2^n), u (φ k) p = W p := by
    apply (eventually_all_finset _).mpr
    intro p _
    have s : {W p} ∈ 𝓝 (W p) := isOpen_discrete _ |>.mem_nhds (Set.mem_singleton _)
    exact (tendsto_pi_nhds.mp cv p) s
  obtain ⟨k,hk,st⟩ := ((eventually_ge_atTop n).and ev).exists
  obtain ⟨b,c⟩ := spec (φ k)
  refine ⟨r (φ k),T (φ k),hk.trans ((mono.id_le k).trans b),c,?_⟩
  ext p
  rw [cut,mem_filter,mem_initial]
  by_cases lo : p < 2^n
  · rw [← st p (mem_range.mpr lo)]
    simp [u,lo]
  · simp [lo]

lemma Transit.matching {e j h : ℕ} {W : ℕ → Bool} (t : Transit e j h W) (n : ℕ) :
    ∃ r T, n ≤ r ∧ Moving e j h r T ∧ ∀ p ≤ n, (p ∈ T ↔ W p = true) := by
  obtain ⟨r,T,l,H,eq⟩ := t n
  refine ⟨r,T,l,H,fun p hp => ?_⟩
  have ub := hp.trans_lt Nat.lt_two_pow_self
  have m : p ∈ cut T n ↔ p ∈ initial W n := by rw [eq]
  simpa [cut,mem_initial,ub] using m

def phase (j h : ℕ) : ℚ := 2^h/3^j

theorem Transit.rational {e j h : ℕ} {W : ℕ → Bool} (t : Transit e j h W) :
    RationalTail e W (phase j h) := by
  have ap : 0 < phase j h := by unfold phase; positivity
  refine ⟨ap,?_,?_⟩
  · intro p hp
    obtain ⟨r,T,_,M,m⟩ := t.matching p
    exact M.packet.big p ((m p le_rfl).mpr hp)
  intro n
  obtain ⟨r,T,low,M,eq⟩ := t n
  obtain ⟨l,b⟩ := packet_envelope M.packet M.size n
  rw [eq,M.value] at l b
  have au : phase j h ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast M.shift.1.le)
  unfold phase at *
  constructor
  · exact lt_of_lt_of_le (lt_mul_of_one_lt_right ap (by
      linarith [show (0:ℚ) < 1/2^r by positivity])) l
  · have sm : (1:ℚ)/2^r ≤ 1/2^n := div_le_div_of_nonneg_left (by norm_num)
      (by positivity) (pow_le_pow_right₀ (by norm_num) low)
    have q := mul_le_mul_of_nonneg_right au (by positivity : (0:ℚ) ≤ 1/2^r)
    linarith only [q,sm,b]

#print axioms Huge.many
#print axioms Many.stable
#print axioms Transit.rational
end UnitaryCore

/-! An arithmetical obstruction involving the stabilized prime packet alone.
Its definition makes no reference to an unknown binary exponent, nor to
an unbounded sequence of exact solutions. -/
namespace UnitaryCore
open Finset

lemma Transit.finite_piece {e j h : ℕ} {W : ℕ → Bool} (t : Transit e j h W)
    {U : Finset ℕ} (m : inside W U) :
    ∃ r T, Moving e j h r T ∧ U ⊆ T ∧ ∀ p ∈ U, p ≤ r := by
  obtain ⟨r,T,lo,H,u⟩ := t.matching (U.sup id)
  refine ⟨r,T,H,?_,?_⟩
  · exact fun {p} hp => (u p (Finset.le_sup (f:=id) hp)).mpr (m p hp)
  · exact fun p hp => le_trans (Finset.le_sup (f:=id) hp) lo

lemma Forest.no_square {e a p : ℕ} {S U : Finset ℕ} (H : Forest e a S)
    (pr : p.Prime) (lp : 3 < p) (sub : U ⊆ S) :
    ¬ p*p ∣ (1+3^e)*(∏ q ∈ U, (1+q)) := by
  have c2 := (Nat.coprime_primes pr (by decide : Nat.Prime 2)).mpr (by omega)
  have c3 := (Nat.coprime_primes pr (by decide : Nat.Prime 3)).mpr (by omega)
  exact H.toHyp.obstruction (d:=e) (t:=1) (by simp) (by decide) pr
    (c2.mul_left c2) (c3.mul_left c3) sub

lemma Moving.attached {e j h r p : ℕ} {T : Finset ℕ} (M : Moving e j h r T)
    (mp : p ∈ T) (lo : p ≤ r) : p ∣ ∏ q ∈ T, (1+q) := by
  have pr := M.packet.prime p mp
  have div : p ∣ (1+2^r)*(∏ q ∈ T, (1+q)) := by
    rw [M.packet.eqn]
    exact dvd_mul_of_dvd_right (dvd_prod_of_mem (fun n : ℕ => n) mp) _
  exact (pr.dvd_mul.mp div).resolve_left
    (fun d => (not_lt.mpr lo) (packet_root_moves M.prime pr (M.packet.big p mp) d))

theorem Transit.no_seed {e j h p : ℕ} {W : ℕ → Bool} (t : Transit e j h W) (mp : W p = true) :
    ¬ p ∣ 1+3^e := by
  obtain ⟨r,T,l,M,u⟩ := t.matching p
  obtain ⟨a,S,H,sub⟩ := M.ambient
  have pt := (u p le_rfl).mpr mp
  intro dv
  exact H.no_square (M.packet.prime p pt) (M.packet.big p pt) sub
    (Nat.mul_dvd_mul dv (M.attached pt l))

theorem Transit.spared {e j h : ℕ} {W : ℕ → Bool} (t : Transit e j h W)
    {U : Finset ℕ} (m : inside W U) : ¬3^j ∣ ∏ q ∈ U, (1+q) := by
  obtain ⟨r,T,M,sub,_⟩ := t.finite_piece m
  obtain ⟨x,_,P⟩ := M.quotient
  intro d
  have dvd : 3^j ∣ 2^(r-h)*3^(j-1)*(∏ p ∈ T, p) := by
    rw [← P.eqn]
    exact dvd_mul_of_dvd_right
      (d.trans (prod_dvd_prod_of_subset _ _ (fun n : ℕ => 1+n) sub)) _
  have dd := (P.coprime3.pow_left j).dvd_of_dvd_mul_right dvd
  have d3 := (((by decide : Nat.Coprime 3 2).pow_right (r-h)).pow_left j).dvd_of_dvd_mul_left dd
  have le := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < (3:ℕ))).mp d3
  have := M.cost.1
  omega

/-- Every initial segment of the limit is also a *proper* initial segment of
a finite packet. A fully spent single frontier of residue one is impossible. -/
theorem Transit.single {e j h : ℕ} {W : ℕ → Bool} (t : Transit e j h W)
    (n p u : ℕ) (mp : p ∈ initial W n) (pm : p%3=1) :
    p*(∏ q ∈ initial W n, (1+q)) ≠ 2^u * 3^(j-1) * (∏ q ∈ initial W n, q) := by
  have ex : ∃ q, 2^n ≤ q ∧ W q = true := by
    by_contra! bad
    apply t.rational.infinite
    refine (Set.finite_Iio (2^n)).subset ?_
    intro q hq
    by_contra! hi
    exact bad q (le_of_not_gt hi) hq
  obtain ⟨q,lq,wq⟩ := ex
  obtain ⟨r,T,_,H,m⟩ := t.matching q
  obtain ⟨x,eq,P⟩ := H.quotient
  let U := T.filter (fun z => 2^n ≤ z)
  have sub : U ⊆ T := filter_subset _ _
  have nq : U.Nonempty := ⟨q,mem_filter.mpr ⟨(m q le_rfl).mpr wq,lq⟩⟩
  have eq' : T \ U = initial W n := by
    ext z
    rw [mem_sdiff,mem_initial]
    unfold U
    rw [mem_filter]
    by_cases hz : z < 2^n
    · simp [hz,not_le.mpr hz,m z (by omega)]
    · simp [hz,le_of_not_gt hz]
  have pmem := (mem_initial.mp mp).1
  have pt := (m p (by omega)).mpr (mem_initial.mp mp).2
  intro front
  apply P.no_singleton_cut (u:=u) eq H.prime sub nq pt pm
  · exact fun z hz => pmem.trans_le (mem_filter.mp hz).2
  · rwa [eq']

#print axioms Transit.no_seed
#print axioms Transit.spared
#print axioms Transit.single
end UnitaryCore

/-!
# A necessary infinite configuration for failure of H3

All constraints in DyadicCore are about the fixed e, the two bounded
integers j,h and a set of primes. The varying binary exponent, the
finite supporting sets and even the moving prime r have disappeared.
-/
namespace UnitaryCore
open Finset

structure DyadicCore (e j h : ℕ) (W : ℕ → Bool) : Prop where
  cost : 0 < j ∧ j < e
  shift : (2:ℕ)^h < 3^j ∧ 3^j < 2^(h+1)
  rational : RationalTail e W (phase j h)
  primes : ∀ p, W p = true → p.Prime
  away : ∀ p, W p = true → ¬p ∣ 1+3^e
  closed : ∀ p q : ℕ, W q = true → p.Prime → 3 < p → p ∣ 1+q → W p = true
  once : ∀ U : Finset ℕ, inside W U → ∀ p : ℕ, p.Prime → 3 < p →
    ¬ p*p ∣ (1+3^e)*(∏ q ∈ U, (1+q))
  spared : ∀ U : Finset ℕ, inside W U → ¬3^j ∣ ∏ q ∈ U, (1+q)
  growth : ∀ n, (initial W n).card ≤ (n+1)*(e+n+1)
  single : ∀ n p u : ℕ, p ∈ initial W n → p%3=1 →
    p*(∏ q ∈ initial W n, (1+q)) ≠ 2^u * 3^(j-1) * (∏ q ∈ initial W n, q)

theorem Transit.core {e j h : ℕ} {W : ℕ → Bool} (t : Transit e j h W) :
    DyadicCore e j h W := by
  obtain ⟨_,_,_,H,_⟩ := t 0
  refine ⟨H.cost,H.shift,t.rational,?_,fun _ => t.no_seed,?_,?_,fun _ => t.spared,?_,t.single⟩
  · intro p hp
    obtain ⟨_,_,_,M,u⟩ := t.matching p
    exact M.packet.prime p ((u p le_rfl).mpr hp)
  · intro p q hq pr lp dp
    obtain ⟨_,_,_,M,u⟩ := t.matching (p+q)
    exact (u p (by omega)).mp (M.packet.closed ((u q (by omega)).mpr hq) pr lp dp)
  · intro U m p pp lp
    obtain ⟨_,_,M,s,_⟩ := t.finite_piece m
    obtain ⟨_,_,F,b⟩ := M.ambient
    exact F.no_square pp lp (s.trans b)
  · intro n
    obtain ⟨_,_,_,M,eq⟩ := t n
    rw [←eq]
    exact M.size n

/-- The moving prime packet is stabilized
along a subsequence. The prime-packet statement alone
already gives a sufficient target independent of the original a. -/
theorem failure_dyadic (fail : ¬ H3) :
    ∃ e j h W, Eligible e ∧ DyadicCore e j h W ∧
      Set.Infinite {p | W p = true} ∧ ¬ OneTail W := by
  obtain ⟨e,he,hu⟩ := failure_huge fail
  obtain ⟨j,h,m⟩ := hu.many (by have := he.1; omega) he.2.1
  obtain ⟨W,t⟩ := m.stable
  exact ⟨e,j,h,W,he,t.core,t.rational.infinite,t.rational.no_one_tail⟩

theorem enough_for_H3 (no : ∀ e j h W, Eligible e → DyadicCore e j h W → False) : H3 := by
  by_contra fail
  obtain ⟨e,j,h,W,he,C,_⟩ := failure_dyadic fail
  exact no e j h W he C

#print axioms failure_dyadic
#print axioms enough_for_H3
end UnitaryCore

/-!
# What happens if only finitely many Mersenne primes persist

For any dyadic core we count *all* splits, including ones far from
its tips. Every sufficiently high vertex has one child and a successor
which is an odd power of two times that child.
-/
namespace UnitaryCore
open Finset

def newLeaves (W : ℕ → Bool) := {q : ℕ | W q = true ∧ ordCompl[2] (1+q) = 1}
def pays (W : ℕ → Bool) := {q : ℕ | W q = true ∧ q%3 = 2}
def forked (W : ℕ → Bool) :=
  {q : ℕ | W q = true ∧ ∃ p r, W p = true ∧ W r = true ∧ p ∣ 1+q ∧ r ∣ 1+q ∧ p ≠ r}

variable {e j h : ℕ} {W : ℕ → Bool}

lemma DyadicCore.pays_finite (C : DyadicCore e j h W) : (pays W).Finite := by
  by_contra hi
  obtain ⟨T,sub,sz⟩ := Set.Infinite.exists_subset_card_eq hi j
  have mem : inside W T := fun _ hp => (sub hp).1
  apply C.spared T mem
  rw [← sz,← Finset.prod_const]
  apply Finset.prod_dvd_prod_of_dvd
  intro p hp
  have := (sub hp).2
  omega

lemma DyadicCore.down (C : DyadicCore e j h W) {p q : ℕ}
    (mp : W p = true) (mq : W q = true) (d : p ∣ 1+q) : p < q := by
  have lp := C.rational.large p mp
  have lq := C.rational.large q mq
  have oq := Nat.odd_iff.mp ((C.primes q mq).odd_of_ne_two (by omega))
  have op := (C.primes p mp).odd_of_ne_two (by omega)
  have div := (Nat.coprime_two_left.mpr op).mul_dvd_of_dvd_of_dvd (by omega : 2 ∣ 1+q) d
  have h := Nat.le_of_dvd (by omega : 0 < 1+q) div
  omega

lemma DyadicCore.parent_unique (C : DyadicCore e j h W) {p q r : ℕ}
    (mp : W p = true) (mq : W q = true) (mr : W r = true)
    (dp : p ∣ 1+q) (dr : p ∣ 1+r) : q = r := by
  by_contra ne
  have mem : inside W {q,r} := by
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl <;> assumption
  apply C.once _ mem p (C.primes _ mp) (C.rational.large _ mp)
  apply dvd_mul_of_dvd_right
  rw [prod_insert (by simpa using ne : q ∉ ({r} : Finset ℕ)),prod_singleton]
  exact Nat.mul_dvd_mul dp dr

lemma DyadicCore.edge_count (C : DyadicCore e j h W) {T : Finset ℕ} (sub : inside W T) :
    splits T ≤ (tips T).card := by
  have edge : (∑ q ∈ T, (kids T q).card) ≤ T.card := by
    simp only [kids,card_filter]
    rw [sum_comm]
    calc
      _ ≤ ∑ _p ∈ T, (1:ℕ) := by
        apply sum_le_sum
        intro p hp
        rw [← card_filter]
        apply card_le_one.mpr
        intro q hq r hr
        obtain ⟨mq,dq⟩ := mem_filter.mp hq
        obtain ⟨mr,dr⟩ := mem_filter.mp hr
        exact C.parent_unique (sub p hp) (sub q mq) (sub r mr) dq dr
      _ = _ := by simp
  have vertex : (∑ q ∈ T, (kids T q).card) + (tips T).card = T.card + splits T := by
    unfold tips splits
    rw [card_filter,← sum_add_distrib]
    calc
      _ = ∑ q ∈ T, (1 + ((kids T q).card - 1)) := by
        apply sum_congr rfl
        intro q _
        split_ifs <;> omega
      _ = _ := by simp [sum_add_distrib]
  omega

lemma DyadicCore.odd_factor (C : DyadicCore e j h W) {p q : ℕ}
    (mq : W q = true) (nb : q%3 ≠ 2)
    (pr : p.Prime) (d : p ∣ ordCompl[2] (1+q)) : W p = true ∧ p ∣ 1+q := by
  have d' := d.trans (Nat.ordCompl_dvd (1+q) 2)
  have p2 : p ≠ 2 := by
    rintro rfl
    exact Nat.not_dvd_ordCompl (n:=1+q) (by decide) (by omega) d
  have := pr.two_le
  have p3 : p ≠ 3 := by rintro rfl; omega
  exact ⟨C.closed p q mq pr (by omega) d',d'⟩

lemma DyadicCore.prefix_tip (C : DyadicCore e j h W) (n : ℕ) :
    (↑(tips (initial W n)) : Set ℕ) ⊆ newLeaves W ∪ pays W := by
  intro q hq
  obtain ⟨hq,k⟩ := mem_filter.mp hq
  obtain ⟨lo,mq⟩ := mem_initial.mp hq
  by_cases nb : q%3 = 2
  · exact Or.inr ⟨mq,nb⟩
  refine Or.inl ⟨mq,?_⟩
  by_contra no
  obtain ⟨p,pr,d⟩ := Nat.exists_prime_and_dvd no
  obtain ⟨mp,dp⟩ := C.odd_factor mq nb pr d
  have l := C.down mp mq dp
  have child : p ∈ kids (initial W n) q := mem_filter.mpr ⟨mem_initial.mpr ⟨l.trans lo,mp⟩,dp⟩
  exact (not_lt.mpr k.le) (Finset.card_pos.mpr ⟨p,child⟩)

theorem DyadicCore.forks_finite (C : DyadicCore e j h W)
    (fin : (newLeaves W).Finite) : (forked W).Finite := by
  have f := fin.union C.pays_finite
  by_contra hi
  obtain ⟨T,sub,sz⟩ := Set.Infinite.exists_subset_card_eq hi (f.toFinset.card+1)
  let n := T.sup id
  let U := initial W n
  have tu : T ⊆ U := by
    intro q hq
    exact mem_initial.mpr ⟨lt_of_le_of_lt (Finset.le_sup (f:=id) hq)
      Nat.lt_two_pow_self,(sub hq).1⟩
  have low : T.card ≤ splits U := by
    calc
      _ = ∑ _q ∈ T, (1:ℕ) := by simp
      _ ≤ ∑ q ∈ T, ((kids U q).card - 1) := by
        apply sum_le_sum
        intro q hq
        obtain ⟨mq,p,r,mp,mr,dp,dr,ne⟩ := sub hq
        have l := (mem_initial.mp (tu hq)).1
        have pc : p ∈ kids U q :=
          mem_filter.mpr ⟨mem_initial.mpr ⟨(C.down mp mq dp).trans l,mp⟩,dp⟩
        have rc : r ∈ kids U q :=
          mem_filter.mpr ⟨mem_initial.mpr ⟨(C.down mr mq dr).trans l,mr⟩,dr⟩
        have two : ¬ (kids U q).card ≤ 1 := fun h => ne (card_le_one.mp h p pc r rc)
        omega
      _ ≤ _ := Finset.sum_le_sum_of_subset tu
  have high := C.edge_count (T:=U) (fun _ hp => (mem_initial.mp hp).2)
  have cov : tips U ⊆ f.toFinset := fun _ hp => f.mem_toFinset.mpr (C.prefix_tip n hp)
  have := Finset.card_le_card cov
  omega

#print axioms DyadicCore.forks_finite
end UnitaryCore

namespace UnitaryCore
open Finset
variable {e j h : ℕ} {W : ℕ → Bool}

/-- The map fixes vertices without a parent. Only the edges in the
infinite core count here. -/
noncomputable def up (W : ℕ → Bool) (p : ℕ) : ℕ := by
  classical
  exact if ex : ∃ q, W q = true ∧ p ∣ 1+q then ex.choose else p

lemma DyadicCore.up_eq (C : DyadicCore e j h W) {p q : ℕ} (mp : W p = true)
    (mq : W q = true) (div : p ∣ 1+q) : up W p = q := by
  have ex : ∃ r, W r = true ∧ p ∣ 1+r := ⟨q,mq,div⟩
  rw [up,dif_pos ex]
  exact C.parent_unique mp ex.choose_spec.1 mq ex.choose_spec.2 div

lemma DyadicCore.up_moves (C : DyadicCore e j h W) (p : ℕ) (mp : W p = true) :
    W (up W p) = true ∧ p ≤ up W p := by
  by_cases ex : ∃ q, W q = true ∧ p ∣ 1+q
  · rw [up,dif_pos ex]
    exact ⟨ex.choose_spec.1,(C.down mp ex.choose_spec.1 ex.choose_spec.2).le⟩
  rw [up,dif_neg ex]
  exact ⟨mp,le_rfl⟩

lemma used_edge {p q : ℕ} (pq : p < q) (step : up W p = q) : p ∣ 1+q := by
  unfold up at step
  split_ifs at step with ex
  · rw [← step]
    exact ex.choose_spec.2
  · omega

lemma DyadicCore.charge_two (C : DyadicCore e j h W) {p q : ℕ}
    (mp : W p = true) (mq : W q = true)
    (nb : q%3 ≠ 2) (nf : q ∉ forked W) (dp : p ∣ 1+q) :
    1+q = 2^((1+q).factorization 2)*p := by
  let y := ordCompl[2] (1+q)
  have val : 2^((1+q).factorization 2)*y = 1+q := Nat.ordProj_mul_ordCompl_eq_self _ _
  have py : p ∣ y := by
    have cp := (Nat.coprime_primes (C.primes p mp) (by decide : Nat.Prime 2)).mpr
      (by have := C.rational.large p mp; omega)
    apply (cp.pow_right ((1+q).factorization 2)).dvd_of_dvd_mul_left
    rwa [val]
  obtain ⟨k,eq⟩ := py
  by_cases h1 : k=1
  · rw [h1,mul_one] at eq
    rw [← eq]
    exact val.symm
  obtain ⟨r,pr,dr⟩ := Nat.exists_prime_and_dvd h1
  have ry : r ∣ y := eq ▸ dvd_mul_of_dvd_right dr p
  obtain ⟨mr,dq⟩ := C.odd_factor mq nb pr ry
  have same : p = r := by
    by_contra ne
    exact nf ⟨mq,p,r,mp,mr,dp,dq,ne⟩
  subst r
  have sq : p*p ∣ y := by rw [eq]; exact Nat.mul_dvd_mul dvd_rfl dr
  have sn : inside W {q} := by
    intro x hx
    rw [mem_singleton.mp hx]
    exact mq
  exfalso
  apply C.once _ sn p (C.primes p mp) (C.rational.large p mp)
  rw [prod_singleton]
  exact dvd_mul_of_dvd_right (sq.trans (Nat.ordCompl_dvd (1+q) 2)) _

def Calm (W : ℕ → Bool) (N : ℕ) := ∀ q : ℕ, W q = true → N ≤ q →
  q ∉ newLeaves W ∧ q ∉ pays W ∧ q ∉ forked W

theorem DyadicCore.calm (C : DyadicCore e j h W) (fin : (newLeaves W).Finite) :
    ∃ N, Calm W N := by
  obtain ⟨s,b⟩ := (fin.union (C.pays_finite.union (C.forks_finite fin))).bddAbove
  refine ⟨s+1,fun q _ hq => ?_⟩
  have n : q ∉ newLeaves W ∪ (pays W ∪ forked W) := fun a => not_lt.mpr (b a) hq
  exact ⟨fun a => n (Or.inl a),fun a => n (Or.inr (Or.inl a)),
    fun a => n (Or.inr (Or.inr a))⟩

theorem DyadicCore.preimage {N : ℕ} (C : DyadicCore e j h W) (ok : Calm W N)
    (q : ℕ) (mq : W q = true) (hq : N ≤ q) :
    ∃! p, W p = true ∧ p < q ∧ up W p = q := by
  obtain ⟨ne,nb,nf⟩ := ok q mq hq
  obtain ⟨p,pr,d⟩ := Nat.exists_prime_and_dvd
    (show ordCompl[2] (1+q) ≠ 1 from fun a => ne ⟨mq,a⟩)
  obtain ⟨mp,dp⟩ := C.odd_factor mq (fun a => nb ⟨mq,a⟩) pr d
  refine ⟨p,⟨mp,C.down mp mq dp,C.up_eq mp mq dp⟩,?_⟩
  rintro r ⟨mr,l,u⟩
  by_contra n
  exact nf ⟨mq,r,p,mr,mp,used_edge l u,dp,n⟩

lemma DyadicCore.good_mod (C : DyadicCore e j h W) {p : ℕ}
    (mp : W p = true) (nb : p ∉ pays W) : p%3 = 1 := by
  have no := Nat.prime_three.coprime_iff_not_dvd.mp
    ((Nat.coprime_primes (by decide : Nat.Prime 3) (C.primes p mp)).mpr
      (ne_of_lt (C.rational.large p mp)))
  have neq : p%3 ≠ 2 := fun a => nb ⟨mp,a⟩
  omega

theorem DyadicCore.odd_step {N p q : ℕ} (C : DyadicCore e j h W) (ok : Calm W N)
    (mp : W p = true) (mq : W q = true) (hp : N ≤ p)
    (pq : p < q) (step : up W p = q) :
    ∃ t : ℕ, Odd t ∧ q+1 = 2^t*p := by
  have a := ok p mp hp
  have b := ok q mq (hp.trans pq.le)
  have pm := C.good_mod mp a.2.1
  have qm := C.good_mod mq b.2.1
  have dy := C.charge_two mp mq (by omega) b.2.2 (used_edge pq step)
  rw [add_comm 1 q] at dy
  refine ⟨_,?_,dy⟩
  by_contra odd
  obtain ⟨k,hk⟩ := Nat.not_odd_iff_even.mp odd
  have g : (2:ℕ)^(q+1).factorization 2 ≡ 1 [MOD 3] := by
    rw [hk,← two_mul,pow_mul]
    simpa using (show (2:ℕ)^2 ≡ 1 [MOD 3] by decide).pow k
  have h := g.mul (show p ≡ 1 [MOD 3] from pm)
  rw [← dy] at h
  change (q+1)%3 = 1 at h
  omega

#print axioms DyadicCore.preimage
#print axioms DyadicCore.odd_step
end UnitaryCore

/-!
# Infinite parent paths for Erdős 1052

For AaronChapman's H3 (#219757), following the prime forest viewpoint of
futurum-dev (#65946), VestigeClub and adammcarter. This abstract argument
uses only existence of smaller preimages beyond the cutoff. Every vertex
is reached from below the cutoff. Removing a forward-closed set preserves
this finite cover by orbits, and an infinite remainder contains a ray.
-/

namespace UnitaryCore

/-- A strictly increasing parent path at or above the cutoff. -/
def Ray (A : ℕ → Prop) (parent : ℕ → ℕ) (N : ℕ) (p : ℕ → ℕ) : Prop :=
  (∀ i, A (p i) ∧ N ≤ p i ∧ parent (p i) = p (i+1)) ∧ StrictMono p

/-- Following smaller preimages must take a vertex below the cutoff. -/
private lemma ray_start {A : ℕ → Prop} {parent : ℕ → ℕ} {N : ℕ}
    (fib : ∀ q, A q → N ≤ q → ∃ p, A p ∧ p < q ∧ parent p = q)
    (q : ℕ) (aq : A q) :
    ∃ z, z < N ∧ A z ∧ ∃ i : ℕ, parent^[i] z = q := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    rcases lt_or_ge q N with small|large
    · exact ⟨q,small,aq,0,rfl⟩
    obtain ⟨p,ap,lt,eq⟩ := fib q aq large
    obtain ⟨z,low,az,i,hi⟩ := ih p lt ap
    exact ⟨z,low,az,i+1,by rw [Function.iterate_succ_apply',hi,eq]⟩

/-- An infinite remainder after deleting a forward-closed set B contains
a strictly increasing parent path disjoint from B. -/
theorem ray_avoiding {A : ℕ → Prop} {parent : ℕ → ℕ} {N : ℕ} {B : Set ℕ}
    (inf : Set.Infinite {p | A p ∧ p ∉ B})
    (move : ∀ p, A p → A (parent p) ∧ p ≤ parent p)
    (fib : ∀ q, A q → N ≤ q → ∃ p, A p ∧ p < q ∧ parent p = q)
    (closed : ∀ p ∈ B, parent p ∈ B) :
    ∃ p, Ray A parent N p ∧ Disjoint B (Set.range p) := by
  let starts := {z | z < N ∧ A z}
  let outside : ℕ → Set ℕ := fun z => {q | q ∉ B ∧ ∃ i : ℕ, parent^[i] z = q}
  have fs : starts.Finite := (Set.finite_Iio N).subset (fun _ hz => hz.1)
  have some_orbit : ∃ z ∈ starts, (outside z).Infinite := by
    by_contra none
    have fin (z : ℕ) (hz : z ∈ starts) : (outside z).Finite := by
      by_contra h
      exact none ⟨z,hz,h⟩
    apply inf
    apply (fs.biUnion fin).subset
    intro q hq
    obtain ⟨z,low,az,hit⟩ := ray_start fib q hq.1
    exact Set.mem_iUnion₂.mpr ⟨z,⟨low,az⟩,hq.2,hit⟩
  obtain ⟨z,hz,unbounded⟩ := some_orbit
  let f : ℕ → ℕ := fun i => parent^[i] z
  have step (i : ℕ) : parent (f i) = f (i+1) := (Function.iterate_succ_apply' parent i z).symm
  have member (i : ℕ) : A (f i) := by
    induction i with
    | zero => exact hz.2
    | succ i ih => rw [← step]; exact (move _ ih).1
  have mono : Monotone f := by
    apply monotone_nat_of_le_succ
    intro i
    rw [← step]
    exact (move _ (member i)).2
  have later (i : ℕ) : ∃ j, i < j ∧ f j ∉ B ∧ f i < f j := by
    obtain ⟨q,⟨out,j,rfl⟩,lt⟩ := unbounded.exists_gt (f i)
    exact ⟨j,lt_of_not_ge (fun ge => lt.not_ge (mono ge)),out,lt⟩
  have avoid (i : ℕ) : f i ∉ B := by
    intro entry
    obtain ⟨j,lt,out,_⟩ := later i
    apply out
    have tail (k : ℕ) (hk : i ≤ k) : f k ∈ B := by
      induction k, hk using Nat.le_induction with
      | base => exact entry
      | succ k _ ih => rw [← step]; exact closed _ ih
    exact tail j lt.le
  have strict : StrictMono f := by
    apply strictMono_nat_of_lt_succ
    intro i
    apply lt_of_le_of_ne (mono (Nat.le_succ i))
    intro eq
    have fix : parent (f i) = f i := (step i).trans eq.symm
    have tail (k : ℕ) (hk : i ≤ k) : f k = f i := by
      induction k, hk using Nat.le_induction with
      | base => rfl
      | succ k _ ih => rw [← step,ih,fix]
    obtain ⟨j,lt,_,gt⟩ := later i
    exact gt.ne' (tail j lt.le)
  refine ⟨fun i => f (N+i),⟨?_,?_⟩,?_⟩
  · intro i
    exact ⟨member _,(Nat.le_add_right N i).trans strict.le_apply,
      step (N+i)⟩
  · exact fun _ _ lt => strict (Nat.add_lt_add_left lt N)
  · apply Set.disjoint_left.mpr
    rintro _ mem ⟨i,rfl⟩
    exact avoid _ mem

/-- Either two disjoint rays exist, or one ray covers all but finitely
many vertices of the parent graph. -/
theorem ray_split {A : ℕ → Prop} {parent : ℕ → ℕ} {N : ℕ}
    (inf : Set.Infinite {p | A p})
    (move : ∀ p, A p → A (parent p) ∧ p ≤ parent p)
    (fib : ∀ q, A q → N ≤ q → ∃! p, A p ∧ p < q ∧ parent p = q) :
    (∃ p q, Ray A parent N p ∧ Ray A parent N q ∧ Disjoint (Set.range p) (Set.range q)) ∨
      ∃ p, Ray A parent N p ∧ Set.Finite {q | A q ∧ q ∉ Set.range p} := by
  have pred := fun q aq l => (fib q aq l).exists
  obtain ⟨p,hp,_⟩ := ray_avoiding (B := ∅) (by simpa using inf) move pred
    (fun _ h => h.elim)
  by_cases fin : Set.Finite {q | A q ∧ q ∉ Set.range p}
  · exact Or.inr ⟨p,hp,fin⟩
  have closed : ∀ q ∈ Set.range p, parent q ∈ Set.range p := by
    rintro _ ⟨i,rfl⟩
    exact ⟨i+1,(hp.1 i).2.2.symm⟩
  obtain ⟨q,hq,dis⟩ := ray_avoiding fin move pred closed
  exact Or.inl ⟨p,q,hp,hq,dis⟩

#print axioms ray_split

end UnitaryCore

/-! The exact H3 forces a strong alternative if false. A set of
stationary primes must contain either infinitely many actual Mersenne
primes, or at least two disjoint infinite prime chains. -/
namespace UnitaryCore
open Finset

def PureRay (W : ℕ → Bool) (p : ℕ → ℕ) : Prop :=
  (∀ i, W (p i) = true ∧ (p i).Prime ∧ 3 < p i ∧ p i % 3 = 1) ∧
  StrictMono p ∧ ∃ t : ℕ → ℕ, (∀ i, Odd (t i)) ∧ ∀ i, p (i+1)+1 = 2^(t i)*p i

variable {e j h : ℕ} {W : ℕ → Bool}

lemma DyadicCore.pure_ray {p : ℕ → ℕ} {N : ℕ} (C : DyadicCore e j h W)
    (ok : Calm W N) (ray : Ray (fun a => W a = true) (up W) N p) : PureRay W p := by
  obtain ⟨mem,inc⟩ := ray
  have step (i : ℕ) := C.odd_step ok (mem i).1 (mem (i+1)).1 (mem i).2.1
    (inc (Nat.lt_succ_self _)) (mem i).2.2
  choose t odd eq using step
  refine ⟨fun i => ?_,inc,t,odd,eq⟩
  obtain ⟨mp,l,_⟩ := mem i
  exact ⟨mp,C.primes _ mp,C.rational.large _ mp,C.good_mod mp (ok _ mp l).2.1⟩

lemma PureRay.cofinite {p : ℕ → ℕ} (A : PureRay W p)
    (fin : Set.Finite {q | W q = true ∧ q ∉ Set.range p}) : OneTail W := by
  obtain ⟨mem,inc,t,ot,st⟩ := A
  let F := insert (p 0) fin.toFinset
  refine ⟨F,p,t,fun i => (mem i).2.1,fun i => by have := (mem i).2.2.1; omega,
    fun i => (ot i).pos,st,?_,?_⟩
  · intro i hi
    rcases mem_insert.mp hi with h|h
    · have := inc.injective h
      omega
    exact (fin.mem_toFinset.mp h).2 ⟨i+1,rfl⟩
  intro q
  constructor
  · intro mq
    by_cases hp : q ∈ Set.range p
    · obtain ⟨i,rfl⟩ := hp
      cases i with
      | zero => exact Or.inl (mem_insert_self ..)
      | succ i => exact Or.inr ⟨i,rfl⟩
    exact Or.inl (mem_insert_of_mem (fin.mem_toFinset.mpr ⟨mq,hp⟩))
  · rintro (hf|⟨i,rfl⟩)
    · rcases mem_insert.mp hf with rfl|h
      · exact (mem 0).1
      · exact (fin.mem_toFinset.mp h).1
    · exact (mem (i+1)).1

def TwoRays (W : ℕ → Bool) : Prop :=
  ∃ p q, PureRay W p ∧ PureRay W q ∧ Disjoint (Set.range p) (Set.range q)

theorem DyadicCore.alternatives (C : DyadicCore e j h W) :
    Set.Infinite (newLeaves W) ∨ TwoRays W := by
  by_cases fin : (newLeaves W).Finite
  · obtain ⟨N,ok⟩ := C.calm fin
    have r := ray_split (A:=fun p => W p = true) (N:=N) (parent:=up W)
      C.rational.infinite C.up_moves (C.preimage ok)
    rcases r with ⟨p,q,hp,hq,d⟩|⟨p,hp,cover⟩
    · exact Or.inr ⟨p,q,C.pure_ray ok hp,C.pure_ray ok hq,d⟩
    · exact False.elim (C.rational.no_one_tail ((C.pure_ray ok hp).cofinite cover))
  · exact Or.inl fin

theorem DyadicCore.is_mersenne {p : ℕ} (C : DyadicCore e j h W) (mp : p ∈ newLeaves W) :
    p.Prime ∧ ∃ m : ℕ, m.Prime ∧ Odd m ∧ p = 2^m-1 := by
  obtain ⟨hp,pow⟩ := mp
  let m := (1+p).factorization 2
  have eq : 2^m = 1+p := by
    simpa only [pow,Nat.mul_one] using Nat.ordProj_mul_ordCompl_eq_self (1+p) 2
  have pm : m.Prime := Nat.Prime.of_mersenne (by
    have h : p = mersenne m := by unfold mersenne; omega
    exact h ▸ C.primes p hp)
  have ne : m ≠ 2 := by
    have := C.rational.large p hp
    intro h
    rw [h] at eq
    omega
  exact ⟨C.primes p hp,m,pm,pm.odd_of_ne_two ne,by omega⟩

theorem failure_alternatives (fail : ¬ H3) :
    ∃ e j h W, Eligible e ∧ DyadicCore e j h W ∧
    (Set.Infinite {p : ℕ | W p = true ∧ p.Prime ∧ ∃ m : ℕ, m.Prime ∧ Odd m ∧ p = 2^m-1}
      ∨ TwoRays W) := by
  obtain ⟨e,j,h,W,he,C,_⟩ := failure_dyadic fail
  refine ⟨e,j,h,W,he,C,?_⟩
  rcases C.alternatives with left|right
  · exact Or.inl (left.mono (fun _ hp => ⟨hp.1,C.is_mersenne hp⟩))
  · exact Or.inr right

#print axioms DyadicCore.alternatives
#print axioms failure_alternatives
end UnitaryCore

/-!
# A restriction modulo five on the binary shifts in each prime chain

A prime chain with odd shifts eventually stays in residue 1 or in
residue 3 modulo five. This restricts the future shifts to just
one residue class modulo four, with the same representative.
-/
namespace UnitaryCore

lemma five_edge {x y t : ℕ} (tx : Odd t) (eq : y+1 = 2^t*x)
    (yr : y%5 ≠ 0) (xr : x%5 ≠ 0) :
    y%5 ≠ 4 ∧
    (x%5 = 1 → ((y%5 = 1 ∧ t%4=1) ∨ (y%5 = 2 ∧ t%4=3))) ∧
    (x%5 = 2 → y%5 = 3) ∧
    (x%5 = 3 → y%5 = 3 ∧ t%4 = 3) := by
  have period : (2:ℕ)^t ≡ 2^(t%4) [MOD 5] := by
    conv_lhs => rw [← Nat.mod_add_div t 4,pow_add,pow_mul]
    simpa using ((show (2:ℕ)^4 ≡ 1 [MOD 5] by decide).pow (t/4)).mul_left (2^(t%4))
  have m := period.mul_right x
  rw [←eq] at m
  change (y+1)%5 = (2^(t%4)*x)%5 at m
  have := Nat.odd_iff.mp tx
  rcases (show t%4=1 ∨ t%4=3 by omega) with a|a <;>
    rw [a] at m <;> norm_num at m <;> omega

theorem five_stabilizes {p t : ℕ → ℕ} (pr : ∀ i, (p i).Prime)
    (inc : StrictMono p) (od : ∀ i, Odd (t i))
    (st : ∀ i, p (i+1)+1 = 2^(t i)*p i) :
    ∃ c : ℕ, (c=1 ∨ c=3) ∧ ∃ N : ℕ, ∀ i, N ≤ i → p i%5 = c ∧ t i%4 = c := by
  have clean (i : ℕ) (l : 6 ≤ i) : p i%5 ≠ 0 := by
    have pi : i ≤ p i := inc.id_le i
    have cp := (Nat.coprime_primes (by decide : Nat.Prime 5) (pr i)).mpr
      (by omega)
    have no := (show Nat.Prime 5 by decide).coprime_iff_not_dvd.mp cp
    omega
  have edge (i : ℕ) (l : 6 ≤ i) := five_edge (od i) (st i) (clean _ (by omega)) (clean i l)
  by_cases occurs : ∃ i, 7 ≤ i ∧ p i%5=3
  · obtain ⟨n,hn,s⟩ := occurs
    refine ⟨3,Or.inr rfl,n,?_⟩
    intro i hi
    induction i,hi using Nat.le_induction with
    | base => exact ⟨s,((edge n (by omega)).2.2.2 s).2⟩
    | succ i le ih =>
      have next := ((edge i (by omega)).2.2.2 ih.1).1
      exact ⟨next,((edge (i+1) (by omega)).2.2.2 next).2⟩
  · push Not at occurs
    have all (i : ℕ) (l : 7 ≤ i) : p i%5 = 1 := by
      have not4 : p i%5 ≠ 4 := by
        obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
        exact (edge k (by omega)).1
      have not2 : p i%5 ≠ 2 := fun eq => occurs (i+1) (by omega) ((edge i (by omega)).2.2.1 eq)
      have := occurs i l
      have := clean i (by omega)
      omega
    refine ⟨1,Or.inl rfl,7,fun i l => ⟨all i l,?_⟩⟩
    have h := (edge i (by omega)).2.1 (all i l)
    have := all (i+1) (by omega)
    omega

def NarrowRay (W : ℕ → Bool) (p : ℕ → ℕ) : Prop :=
  StrictMono p ∧ ∃ c : ℕ, (c=1 ∨ c=3) ∧ ∃ t : ℕ → ℕ, ∀ i,
    W (p i) = true ∧ (p i).Prime ∧ p i%3 = 1 ∧ p i%5 = c ∧
    t i%4 = c ∧ p (i+1)+1 = 2^(t i)*p i

theorem PureRay.narrow {W : ℕ → Bool} {p : ℕ → ℕ} (H : PureRay W p) :
    ∃ q, NarrowRay W q ∧ Set.range q ⊆ Set.range p := by
  obtain ⟨mem,inc,t,ot,st⟩ := H
  obtain ⟨c,r,N,h⟩ := five_stabilizes (fun i => (mem i).2.1) inc ot st
  refine ⟨fun i => p (N+i),⟨fun i j lt => inc (by omega),c,r,fun i => t (N+i),
    fun i => ?_⟩,?_⟩
  · obtain ⟨a,b,_,d⟩ := mem (N+i)
    obtain ⟨x,y⟩ := h (N+i) (by omega)
    exact ⟨a,b,d,x,y,st (N+i)⟩
  · rintro _ ⟨i,rfl⟩
    exact ⟨N+i,rfl⟩

theorem failure_narrow (fail : ¬ H3) :
    ∃ e j h W, Eligible e ∧ DyadicCore e j h W ∧
      (Set.Infinite {p : ℕ | W p = true ∧ p.Prime ∧ ∃ m : ℕ, m.Prime ∧ Odd m ∧ p = 2^m-1}
      ∨ ∃ p q, NarrowRay W p ∧ NarrowRay W q ∧ Disjoint (Set.range p) (Set.range q)) := by
  obtain ⟨e,j,h,W,el,C,alt⟩ := failure_alternatives fail
  refine ⟨e,j,h,W,el,C,?_⟩
  rcases alt with primes|⟨p,q,hp,hq,dis⟩
  · exact Or.inl primes
  obtain ⟨p',a,ap⟩ := hp.narrow
  obtain ⟨q',b,bq⟩ := hq.narrow
  exact Or.inr ⟨p',q',a,b,dis.mono ap bq⟩

#print axioms five_stabilizes
#print axioms failure_narrow
end UnitaryCore
