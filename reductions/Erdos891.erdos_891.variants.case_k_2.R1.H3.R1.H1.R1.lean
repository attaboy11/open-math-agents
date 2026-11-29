import OMAReductions.R_Erdos891_erdos_891_variants_case_k_2_R1_H3_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.NormNum

/-!
# Six consecutive integers around a smooth square

The target, due to rickmanelius (merged reduction #38051), concerns the branch
`M = 9 (2^u 3^v)^4`, `u > 0`, of Erdős problem 891 for `k=2`. We reuse its
coprime-factor counting argument and its modular power-period method. The sibling
proof by Genbox (#43508) treats `4r⁴` using a Sophie Germain factorization.

The finite sieve below handles 136 of 144 exponent pairs modulo 12 by exhibiting
`M-3`, `M-2`, `M-1` or `M+2` with at least three distinct prime factors. The
remaining pairs have `u ≡ 2 (mod 3)` and `v ≡ 4 (mod 6)`. In an unsuccessful
window around `M=s²`, the five numbers `s±1`, `M/2±1` and `M/3-1` would all be
prime powers. H1 isolates the elementary question of classifying prime powers
beside 2,3-smooth integers. H2 concerns simultaneous primes on the residual
progression. The result is conditional on H1 and H2.

Parent reduction: https://github.com/lefttosolve2/open-math-agents/pull/38051
Sibling proof: https://github.com/lefttosolve2/open-math-agents/pull/43508
Problem: https://www.erdosproblems.com/891
-/

/-! A modulo-seven partial result for Erdős 891, in the 9r⁴ branch. The factor-count
argument follows rickmanelius's modulo-five decomposition in reduction PR #38051. -/
namespace SevenWindow
open ArithmeticFunction Finset
open scoped ArithmeticFunction.omega

private lemma seven_mod_sixteen (k : ℕ) : (7:ℕ)^k % 16 = 1 ∨ 7^k % 16 = 7 := by
  induction k with
  | zero => decide
  | succ k ih => rw [pow_succ, Nat.mul_mod]; rcases ih with hh | hh <;> simp [hh]

lemma seven_square_smooth {s a b k : ℕ} (hs : s = 2^a * 3^b) (h : s+1 = (7^k)^2) : s ≤ 48 := by
  have one : 1 ≤ (7:ℕ)^k := Nat.one_le_pow _ _ (by decide)
  have fac : (7^k+1)*(7^k-1) = s := by
    have z := Nat.sq_sub_sq ((7:ℕ)^k) 1
    simp only [one_pow] at z
    omega
  have ds : 7^k+1 ∣ s := ⟨7^k-1,fac.symm⟩
  rw [hs] at ds
  have r3 : 7^k % 3 = 1 := by simpa [Nat.ModEq] using ((by decide : 7 ≡ 1 [MOD 3]).pow k)
  have cop : Nat.Coprime (7^k+1) (3^b) := by
    apply Nat.Coprime.pow_right
    apply (Nat.prime_three.coprime_iff_not_dvd).2 (by omega) |>.symm
  obtain ⟨u, _, hu⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (cop.dvd_of_dvd_mul_right ds)
  have r16 := seven_mod_sixteen k
  have u4 : u < 4 := by
    by_contra! hlarge
    have d16 : 16 ∣ 2^u := by exact (pow_dvd_pow 2 hlarge)
    rw [← hu] at d16
    omega
  have bound : 2^u ≤ 8 := Nat.pow_le_pow_right (by decide) (show u ≤ 3 by omega)
  have hk : 7^k ≤ 7 := by omega
  have sq := Nat.mul_le_mul hk hk
  rw [←pow_two] at sq
  omega

lemma plus_not_seven_power {s a b e : ℕ} (hs : s = 2^a * 3^b) (h4 : 4 ∣ s)
    (hl : 48 < s) : s+1 ≠ 7^e := by
  intro he
  rcases Nat.even_or_odd' e with ⟨k,rfl|rfl⟩
  · exact (not_le_of_gt hl) (seven_square_smooth hs (by simpa [two_mul, pow_add, pow_two] using he))
  · have rem : (7:ℕ)^(2*k+1) % 4 = 3 := by
      rw [pow_succ,pow_mul,Nat.mul_mod,Nat.pow_mod]; norm_num
    omega
private lemma seven_mod_three (k : ℕ) : (7:ℕ)^k % 3 = 1 := by
  simpa [Nat.ModEq] using ((by decide : 7 ≡ 1 [MOD 3]).pow k)

private lemma two_factors {q : ℕ} (hq : 1 < q) (h7 : 7 ∣ q) (hnot : ∀ k, q ≠ 7^k) : 2 ≤ ω q := by
  have hpos := cardDistinctFactors_pos.mpr hq
  by_contra! h
  have hone : ω q = 1 := by omega
  obtain ⟨p,e,hp,_,he⟩ := (isPrimePow_nat_iff q).mp (cardDistinctFactors_eq_one_iff.mp hone)
  have seven : Nat.Prime 7 := by decide
  have eq := (Nat.prime_dvd_prime_iff_eq seven hp).mp (seven.dvd_of_dvd_pow (he ▸ h7))
  exact hnot e (by rw [←he,←eq])

/-- Two of the three attainable modulo-seven classes in the 9r⁴ branch. -/
theorem window {s a b : ℕ} (hs : s = 2^a * 3^b) (h4 : 4 ∣ s) (h3 : 3 ∣ s)
    (hL : 48 < s) (res : s^2 % 7 = 1 ∨ s^2 % 7 = 2) :
    ∃ m ∈ Ico (s^2 - 3) (s^2 + 3), 3 ≤ ω m := by
  have M4 : 4 ∣ s^2 := by rw [pow_two]; exact dvd_mul_of_dvd_left h4 _
  have M3 : 3 ∣ s^2 := by rw [pow_two]; exact dvd_mul_of_dvd_left h3 _
  have large : 48 < s^2 := lt_of_lt_of_le hL (Nat.le_self_pow (by decide) _)
  rcases res with h | h
  · refine ⟨s^2-1, mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
    have product : s^2-1 = (s+1)*(s-1) := by simpa using Nat.sq_sub_sq s 1
    have cop : (s+1).Coprime (s-1) := by
      rw [Nat.Coprime]
      have d1 := Nat.gcd_dvd_left (s+1) (s-1)
      have d2 := Nat.gcd_dvd_right (s+1) (s-1)
      have d := Nat.dvd_sub d1 d2
      rw [show s+1-(s-1)=2 by omega] at d
      rcases (Nat.dvd_prime Nat.prime_two).mp d with e|e
      · exact e
      · rw [e] at d2; omega
    have seven : Nat.Prime 7 := by decide
    have div7 : 7 ∣ (s+1)*(s-1) := by rw [←product]; omega
    rw [product,cardDistinctFactors_mul cop]
    rcases seven.dvd_mul.mp div7 with hplus|hminus
    · have htwo := two_factors (q:=s+1) (by omega) hplus (fun k => plus_not_seven_power hs h4 hL)
      have hpos := cardDistinctFactors_pos.mpr (show 1<s-1 by omega)
      omega
    · have htwo := two_factors (q:=s-1) (by omega) hminus (fun k he => by
        have hmod := seven_mod_three k
        omega)
      have hpos := cardDistinctFactors_pos.mpr (show 1<s+1 by omega)
      omega
  · refine ⟨s^2-2, mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
    let q := (s^2-2)/2
    have fac : s^2-2 = 2*q := by dsimp [q]; omega
    have sevenq : 7 ∣ q := by omega
    have twoq := two_factors (q:=q) (by omega) sevenq (fun k he => by
      have hmod := seven_mod_three k
      omega)
    have cop : Nat.Coprime 2 q := (Nat.prime_two.coprime_iff_not_dvd).mpr (by omega)
    have pos := cardDistinctFactors_pos.mpr (show 1<(2:ℕ) by decide)
    rw [fac,cardDistinctFactors_mul cop]
    omega
end SevenWindow

namespace SevenWindow
open Finset ArithmeticFunction
open scoped ArithmeticFunction.omega

private lemma period {B m L n : ℕ} (hm : 1 < m) (h : B^L % m = 1) :
    B^n % m = B^(n%L) % m := by
  have e : B^n = B^(n%L)*(B^L)^(n/L) := by rw [←pow_mul,←pow_add,Nat.mod_add_div]
  rw [e,Nat.mul_mod,Nat.pow_mod (B^L),h,one_pow,Nat.mod_eq_of_lt hm,mul_one,Nat.mod_mod]

private lemma outside_support {p s a b : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3)
    (hs : s=2^a*3^b) : ¬ p ∣ s := by
  rw [hs]; intro h
  rcases hp.dvd_mul.mp h with h|h
  · exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h))
  · exact h3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h))

lemma plus_not_thirteen_power {s a b e : ℕ} (hs : s=2^a*3^b) (hl : 12<s) : s+1 ≠ 13^e := by
  intro h
  have odd : e%2 = 1 := by
    by_contra ho
    have he := period (B:=13) (m:=7) (L:=2) (n:=e) (by decide) (by decide)
    rw [show e%2=0 by omega] at he; norm_num at he
    exact outside_support (p:=7) (by decide) (by decide) (by decide) hs (by omega)
  have n3 : e%3 ≠ 0 := by
    intro hh
    have he := period (B:=13) (m:=61) (L:=3) (n:=e) (by decide) (by decide)
    rw [hh] at he; norm_num at he
    exact outside_support (p:=61) (by decide) (by decide) (by decide) hs (by omega)
  have r8 := period (B:=13) (m:=8) (L:=2) (n:=e) (by decide) (by decide)
  rw [odd] at r8; norm_num at r8
  have ra : a ≤ 2 := by
    by_contra! hh
    have d : 8 ∣ s := hs ▸ dvd_mul_of_dvd_left (show 2^3 ∣ 2^a from pow_dvd_pow 2 hh) _
    omega
  have r9 := period (B:=13) (m:=9) (L:=3) (n:=e) (by decide) (by decide)
  have rb : b ≤ 1 := by
    by_contra! hh
    have d : 9 ∣ s := hs ▸ dvd_mul_of_dvd_right (show 3^2 ∣ 3^b from pow_dvd_pow 3 hh) _
    rcases (show e%3=1 ∨ e%3=2 by omega) with he|he <;> rw [he] at r9 <;> norm_num at r9 <;> omega
  have bound := Nat.mul_le_mul (Nat.pow_le_pow_right (show 0<2 by decide) ra) (Nat.pow_le_pow_right (show 0<3 by decide) rb)
  omega

private lemma two_thirteen {q : ℕ} (hq : 1<q) (hd : 13 ∣ q) (hn : ∀ e, q ≠ 13^e) : 2≤ω q := by
  have pos := cardDistinctFactors_pos.mpr hq
  by_contra! low
  have one : ω q=1 := by omega
  obtain ⟨p,e,hp,_,he⟩ := (isPrimePow_nat_iff q).mp (cardDistinctFactors_eq_one_iff.mp one)
  have prime : Nat.Prime 13 := by decide
  have eq := (Nat.prime_dvd_prime_iff_eq prime hp).mp (prime.dvd_of_dvd_pow (he ▸ hd))
  exact hn e (by rw [←he,←eq])

theorem window_thirteen {s a b : ℕ} (hs : s=2^a*3^b) (h4 : 4 ∣ s) (h3 : 3 ∣ s)
    (hL : 12<s) (res : s^2%13=1 ∨ s^2%13=3) :
    ∃ m ∈ Ico (s^2-3) (s^2+3), 3≤ω m := by
  have M4 : 4 ∣ s^2 := by rw [pow_two]; exact dvd_mul_of_dvd_left h4 _
  have M9 : 9 ∣ s^2 := by rw [pow_two]; exact mul_dvd_mul h3 h3
  have large : 12<s^2 := lt_of_lt_of_le hL (Nat.le_self_pow (by decide) _)
  rcases res with h|h
  · refine ⟨s^2-1,mem_Ico.mpr ⟨by omega,by omega⟩,?_⟩
    have prod : s^2-1=(s+1)*(s-1) := by simpa using Nat.sq_sub_sq s 1
    have cop : (s+1).Coprime (s-1) := by
      rw [Nat.Coprime]; have d1 := Nat.gcd_dvd_left (s+1) (s-1); have d2 := Nat.gcd_dvd_right (s+1) (s-1)
      have d := Nat.dvd_sub d1 d2; rw [show s+1-(s-1)=2 by omega] at d
      rcases (Nat.dvd_prime Nat.prime_two).mp d with e|e
      · exact e
      · rw [e] at d2; omega
    have hd : 13 ∣ (s+1)*(s-1) := by rw [←prod]; omega
    have prime : Nat.Prime 13 := by decide
    rw [prod,cardDistinctFactors_mul cop]
    rcases prime.dvd_mul.mp hd with h|h
    · have htwo := two_thirteen (q:=s+1) (by omega) h (fun e => plus_not_thirteen_power hs (by omega))
      have hpos := cardDistinctFactors_pos.mpr (show 1<s-1 by omega)
      omega
    · have htwo := two_thirteen (q:=s-1) (by omega) h (fun e he => by
        have hm : (13:ℕ)^e % 3=1 := by simpa [Nat.ModEq] using ((by decide : 13 ≡ 1 [MOD 3]).pow e)
        omega)
      have hpos := cardDistinctFactors_pos.mpr (show 1<s+1 by omega)
      omega
  · refine ⟨s^2-3,mem_Ico.mpr ⟨le_rfl,by omega⟩,?_⟩
    let t := (s^2-3)/3
    have fac : s^2-3=3*t := by dsimp [t]; omega
    have ht := two_thirteen (q:=t) (by omega) (by omega) (fun e he => by
      have hmod : (13:ℕ)^e%4=1 := by simpa [Nat.ModEq] using ((by decide : 13 ≡ 1 [MOD 4]).pow e)
      omega)
    have cop : Nat.Coprime 3 t := Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)
    have hpos := cardDistinctFactors_pos.mpr (show 1<(3:ℕ) by decide)
    rw [fac,cardDistinctFactors_mul cop]
    omega
end SevenWindow

namespace SevenWindow

open ArithmeticFunction Finset
open scoped ArithmeticFunction.omega

private theorem seventeen_mod64 (e : ℕ) :
    17^e % 64 = 1 + 16*(e%4) := by
  induction e with
  | zero => decide
  | succ e ih => rw [pow_succ, Nat.mul_mod, ih]; omega

private theorem cofactor17 {q : ℕ} (hq : 1 < q) (hd : 17 ∣ q)
    (hne : ∀ e : ℕ, q ≠ 17^e) : 2 ≤ ω q := by
  by_contra! hbad
  have hp := cardDistinctFactors_pos.mpr hq
  obtain ⟨p, e, hpr, _, hpow⟩ := (isPrimePow_nat_iff q).mp
    (cardDistinctFactors_eq_one_iff.mp (show ω q = 1 by omega))
  have h17 : Nat.Prime 17 := by decide
  have eq : 17 = p := (Nat.prime_dvd_prime_iff_eq h17 hpr).mp
    (h17.dvd_of_dvd_pow (hpow ▸ hd))
  exact hne e (by rw [← hpow, ← eq])

/-- For the two classes ±2 modulo 17, choose the even neighbor divisible by 17.
Its odd cofactor cannot be a pure power of 17 under the stated restrictions. -/
theorem window_seventeen {M : ℕ} (large : 48 < M) (h16 : 16 ∣ M)
    (hgap : 32 ∣ M → 128 ∣ M) (h5 : ¬5 ∣ M) (res : M%17=2 ∨ M%17=15) :
    ∃ m ∈ Ico (M-3) (M+3), 3 ≤ ω m := by
  have h2 := cardDistinctFactors_pos.mpr (show 1 < (2:ℕ) by decide)
  rcases res with hminus | hplus
  · let q := M/2-1
    have fac : M-2 = 2*q := by dsimp [q]; omega
    have odd : ¬2 ∣ q := by dsimp [q]; omega
    have hq : 2 ≤ ω q := by
      apply cofactor17 (by dsimp [q]; omega) (by dsimp [q]; omega)
      intro e he
      have hm : 17^e % 16 = 1 := by
        simpa [Nat.ModEq] using ((by decide : 17 ≡ 1 [MOD 16]).pow e)
      dsimp [q] at he
      omega
    refine ⟨M-2, mem_Ico.mpr ⟨by omega,by omega⟩,?_⟩
    rw [fac,cardDistinctFactors_mul ((Nat.prime_two.coprime_iff_not_dvd).mpr odd)]
    omega
  · let q := M/2+1
    have fac : M+2 = 2*q := by dsimp [q]; omega
    have odd : ¬2 ∣ q := by dsimp [q]; omega
    have hq : 2 ≤ ω q := by
      apply cofactor17 (by dsimp [q]; omega) (by dsimp [q]; omega)
      intro e he
      dsimp [q] at he
      have hm : 17^e % 16 = 1 := by
        simpa [Nat.ModEq] using ((by decide : 17 ≡ 1 [MOD 16]).pow e)
      have h128 := hgap (by omega)
      have h64 := seventeen_mod64 e
      have he4 : 4 ∣ e := by omega
      obtain ⟨k,rfl⟩ := he4
      have hm5 : (17:ℕ)^(4*k) % 5 = 1 := by
        rw [pow_mul]
        simpa [Nat.ModEq] using ((by decide : (17:ℕ)^4 ≡ 1 [MOD 5]).pow k)
      omega
    refine ⟨M+2, mem_Ico.mpr ⟨by omega,by omega⟩,?_⟩
    rw [fac,cardDistinctFactors_mul ((Nat.prime_two.coprime_iff_not_dvd).mpr odd)]
    omega

end SevenWindow

/-! Finite residue classification for the 9r⁴ branch of Erdős problem 891. -/

namespace SevenWindow

private theorem sieve_reduce_power (b n : ℕ) (period : b^12 ≡ 1 [MOD 1547]) :
    b^n ≡ b^(n%12) [MOD 1547] := by
  have h := (period.pow (n / 12)).mul_right (b ^ (n % 12))
  rw [one_pow, one_mul, ← pow_mul, ← pow_add] at h
  rwa [Nat.div_add_mod] at h

private theorem sieve_fourth (u v : ℕ) :
    9*(2^u*3^v)^4 = 9*(16^u*81^v) := by
  rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm u 4, Nat.mul_comm v 4,
    pow_mul, pow_mul 3]
  rfl

private theorem sieve_table :
    ∀ u v : Fin 12, let m := 9*(16^u.val*81^v.val)
      (m%7=1 ∨ m%7=2) ∨ (m%13=1 ∨ m%13=3) ∨
      (m%17=2 ∨ m%17=15) ∨ (m%91=74 ∧ (m%17=8 ∨ m%17=9)) := by
  decide +kernel

/-- The moduli 7, 13 and 17 handle 136 of the 144 exponent pairs. In the
remaining eight classes the candidate is 74 modulo 91 and ±8 modulo 17. -/
theorem residue_sieve (u v : ℕ) :
    let M := 9*(2^u*3^v)^4
    (M%7=1 ∨ M%7=2) ∨ (M%13=1 ∨ M%13=3) ∨
    (M%17=2 ∨ M%17=15) ∨ (M%91=74 ∧ (M%17=8 ∨ M%17=9)) := by
  dsimp only
  rw [sieve_fourth]
  let a : Fin 12 := ⟨u%12, Nat.mod_lt _ (by decide)⟩
  let b : Fin 12 := ⟨v%12, Nat.mod_lt _ (by decide)⟩
  have periodic : 9*(16^u*81^v) ≡ 9*(16^a.val*81^b.val) [MOD 1547] :=
    ((sieve_reduce_power 16 u (by decide)).mul (sieve_reduce_power 81 v (by decide))).mul_left 9
  have rem (m : ℕ) (divides : m ∣ 1547) :
      9*(16^u*81^v)%m = 9*(16^a.val*81^b.val)%m := Nat.ModEq.of_dvd divides periodic
  rw [rem 7 (by decide), rem 13 (by decide), rem 17 (by decide), rem 91 (by decide)]
  exact sieve_table a b

end SevenWindow

namespace OMA.R_Erdos891_erdos_891_variants_case_k_2_R1_H3_R1_H1_R1
open ArithmeticFunction Filter Finset
open scoped ArithmeticFunction.omega

private lemma pair_coprime {s : ℕ} (large : 2<s) (four : 4 ∣ s) : (s+1).Coprime (s-1) := by
  rw [Nat.Coprime]
  have d1 := Nat.gcd_dvd_left (s+1) (s-1)
  have d2 := Nat.gcd_dvd_right (s+1) (s-1)
  have d := Nat.dvd_sub d1 d2
  rw [show s+1-(s-1)=2 by omega] at d
  rcases (Nat.dvd_prime Nat.prime_two).mp d with e|e
  · exact e
  · rw [e] at d2; omega

private lemma window_bounds (M : ℕ) (big : 90000 ≤ M) (d16 : 16 ∣ M) (d9 : 9 ∣ M) :
    (288 < M/2 ∧ 288 < M/3) ∧
    (1 < M/2-1 ∧ 1 < M/2+1 ∧ 1 < M/3-1) ∧
    (Nat.Coprime 2 (M/2-1) ∧ Nat.Coprime 2 (M/2+1) ∧ Nat.Coprime 3 (M/3-1)) ∧
    (M-1 ∈ Ico (M-3) (M+3) ∧ 2*(M/2-1) ∈ Ico (M-3) (M+3) ∧
     2*(M/2+1) ∈ Ico (M-3) (M+3) ∧ 3*(M/3-1) ∈ Ico (M-3) (M+3) ∧ M+1 ∈ Ico (M-3) (M+3)) := by
  simp only [Nat.prime_two.coprime_iff_not_dvd, Nat.prime_three.coprime_iff_not_dvd, mem_Ico]
  omega

private lemma index_bounds (u v s : ℕ) (hu : 0 < u) (ss : 288<s) :
    (0 < 2*u ∧ 0 < 2*v+1 ∧ 1 < s-1 ∧ 1 < s+1) ∧
    (0 < 4*u-1 ∧ 0 < 4*v+2 ∧ 0 < 4*u ∧ 0 < 4*v+1) := by omega

/-- Large 2,3-smooth integers do not have a neighboring proper prime power. -/
def H1 : Prop := ∀ a b : ℕ, 0 < a → 0 < b → 288 < 2^a*3^b →
    ∀ q : ℕ, (q = 2^a*3^b-1 ∨ q = 2^a*3^b+1) → IsPrimePow q → q.Prime

/-- On the residual smooth squares, simultaneous primality of the five cofactors
forces the only remaining candidate in the window, M+1, to have three prime divisors. -/
def H2 : Prop := ∀ᶠ M : ℕ in atTop, ∀ u v : ℕ, 0 < u → M=9*(2^u*3^v)^4 →
    M%91=74 → (M%17=8 ∨ M%17=9) →
    let s := 2^(2*u)*3^(2*v+1)
    (s-1).Prime → (s+1).Prime → (M/2-1).Prime → (M/2+1).Prime → (M/3-1).Prime → 3 ≤ ω (M+1)

section

set_option maxHeartbeats 2200000 in
theorem main : H1 → H2 → OMA.R_Erdos891_erdos_891_variants_case_k_2_R1_H3_R1.H1 := by
  intro near hard
  filter_upwards [hard, eventually_ge_atTop (90000:ℕ)] with M hH2 large a b ha hb hM ha4 hb4
  obtain ⟨u,rfl⟩ : ∃ u, a=4*u := ⟨a/4,by omega⟩
  obtain ⟨v,rfl⟩ : ∃ v, b=4*v+2 := ⟨b/4,by omega⟩
  have hu : 0<u := by omega
  let s := 2^(2*u)*3^(2*v+1)
  have sq : s^2=M := by
    rw [hM]; dsimp [s]; rw [mul_pow,←pow_mul,←pow_mul]
    congr 1 <;> congr 1 <;> omega
  have shape : M=9*(2^u*3^v)^4 := by
    rw [hM,show 4*v+2=v*4+2 by omega,pow_add,mul_pow,←pow_mul,←pow_mul, Nat.mul_comm u 4, Nat.mul_comm v 4]
    ring
  have s4 : 4 ∣ s := dvd_mul_of_dvd_left (show 2^2 ∣ 2^(2*u) from pow_dvd_pow 2 (by omega)) _
  have s3 : 3 ∣ s := dvd_mul_of_dvd_right (dvd_pow_self _ (by omega : 2*v+1≠0)) _
  have ss : 288<s := by
    by_contra! low
    have bd := Nat.pow_le_pow_left low 2
    omega
  have m16 : 16 ∣ M := hM ▸ dvd_mul_of_dvd_left (show 2^4 ∣ 2^(4*u) from pow_dvd_pow 2 (by omega)) _
  have m9 : 9 ∣ M := hM ▸ dvd_mul_of_dvd_right (show 3^2 ∣ 3^(4*v+2) from pow_dvd_pow 3 (by omega)) _
  have gap : 32 ∣ M → 128 ∣ M := by
    intro h32
    by_cases h : 2 ≤ u
    · exact hM ▸ dvd_mul_of_dvd_left (show 2^7 ∣ 2^(4*u) from pow_dvd_pow 2 (by omega)) _
    · have hu1 : u=1 := by omega
      have hodd : 3^(4*v+2)%2=1 := by simpa [Nat.ModEq] using ((by decide : 3 ≡ 1 [MOD 2]).pow (4*v+2))
      rw [hM,hu1] at h32; norm_num at h32; omega
  have m5 : ¬5 ∣ M := by
    rw [hM]; intro h
    rcases Nat.prime_five.dvd_mul.mp h with d|d
    · have := Nat.prime_five.dvd_of_dvd_pow d; norm_num at this
    · have := Nat.prime_five.dvd_of_dvd_pow d; norm_num at this
  have sieve := SevenWindow.residue_sieve u v
  change (9*(2^u*3^v)^4%7=1 ∨ _) ∨ _ at sieve
  rw [←shape] at sieve
  rcases sieve with h7|h13|h17|⟨r91,r17⟩
  · rw [←sq] at h7 ⊢
    exact SevenWindow.window (s:=s) (a:=2*u) (b:=2*v+1) rfl s4 s3 (by omega) h7
  · rw [←sq] at h13 ⊢
    exact SevenWindow.window_thirteen (s:=s) (a:=2*u) (b:=2*v+1) rfl s4 s3 (by omega) h13
  · exact SevenWindow.window_seventeen (by omega) m16 gap m5 h17
  by_contra! none
  have prime_near (x y q d : ℕ) (hx : 0<x) (hy : 0<y) (hsz : 288<2^x*3^y)
      (either : q=2^x*3^y-1 ∨ q=2^x*3^y+1) (ql : 1<q) (dl : 1<d)
      (cop : d.Coprime q) (location : d*q ∈ Ico (M-3) (M+3)) : q.Prime := by
    have h := none (d*q) location
    rw [cardDistinctFactors_mul cop] at h
    have qpos := cardDistinctFactors_pos.mpr ql
    have dpos := cardDistinctFactors_pos.mpr dl
    exact near x y hx hy hsz q either (cardDistinctFactors_eq_one_iff.mp (by omega))
  have pair : (s+1)*(s-1)=M-1 := by rw [←sq]; simpa using (Nat.sq_sub_sq s 1).symm
  obtain ⟨⟨hhalf,hthird⟩,⟨qh0,qh1,qt0⟩,⟨dh0,dh1,dt0⟩,wm,wh0,wh1,wt0,wp⟩ :=
    window_bounds M large m16 m9
  obtain ⟨⟨ux,vy,sm,sp⟩,ax,by',au,bv⟩ := index_bounds u v s hu ss
  have pcop := pair_coprime (show 2<s by omega) s4
  have pm := prime_near (2*u) (2*v+1) (s-1) (s+1) ux vy ss (Or.inl rfl) sm sp pcop (by rw [pair]; exact wm)
  have pp := prime_near (2*u) (2*v+1) (s+1) (s-1) ux vy ss (Or.inr rfl) sp sm pcop.symm (by rw [mul_comm,pair]; exact wm)
  have heq : M/2=2^(4*u-1)*3^(4*v+2) := by
    have z : M=2*(2^(4*u-1)*3^(4*v+2)) := by
      conv_lhs => rw [hM,show 4*u=(4*u-1)+1 by omega,pow_succ]
      ring
    omega
  have teq : M/3=2^(4*u)*3^(4*v+1) := by
    have z : M=3*(2^(4*u)*3^(4*v+1)) := by
      rw [hM,show 4*v+2=(4*v+1)+1 by omega,pow_succ]; ring
    omega
  have hm := prime_near (4*u-1) (4*v+2) (M/2-1) 2 ax by' (heq ▸ hhalf) (Or.inl (by rw [heq])) qh0 (by decide) dh0 wh0
  have hp := prime_near (4*u-1) (4*v+2) (M/2+1) 2 ax by' (heq ▸ hhalf) (Or.inr (by rw [heq])) qh1 (by decide) dh1 wh1
  have ht := prime_near (4*u) (4*v+1) (M/3-1) 3 au bv (teq ▸ hthird) (Or.inl (by rw [teq])) qt0 (by decide) dt0 wt0
  have final := hH2 u v hu shape r91 r17 pm pp hm hp ht
  exact (none (M+1) wp).not_ge final
end

end OMA.R_Erdos891_erdos_891_variants_case_k_2_R1_H3_R1_H1_R1
