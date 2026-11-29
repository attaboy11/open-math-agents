import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.NormNum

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
#print axioms SevenWindow.window
