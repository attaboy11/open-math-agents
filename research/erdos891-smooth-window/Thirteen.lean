import Window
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
#print axioms SevenWindow.window_thirteen
