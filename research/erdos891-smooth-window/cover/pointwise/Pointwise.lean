import H1Proof
import Box512
import ResidualIndices

/-! Bounded pointwise version of the 9r⁴ case of Erdős 891. The argument below
specializes the factor-count argument of the parent reduction, by attaboy11's
team, to individual centers. The residue converse and the checked divisor
table exclude the simultaneous-prime case throughout the exponent box. -/

namespace Erdos891Bounded
open ArithmeticFunction Finset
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

set_option maxHeartbeats 2200000 in
/-- Every such center with exponents at most 512 has a member of the six-integer
window with at least three distinct prime divisors. -/
theorem window512 {M u v : ℕ} (large : 90000 ≤ M) (shape : M=9*(2^u*3^v)^4)
    (hu : 0<u) (ub : u≤512) (vb : v≤512) :
    ∃ m ∈ Ico (M-3) (M+3), 3 ≤ ω m := by
  have near := OMA.solution
  have hM : M=2^(4*u)*3^(4*v+2) := by
    rw [shape,show 4*v+2=v*4+2 by omega,pow_add,mul_pow,←pow_mul,←pow_mul,Nat.mul_comm u 4]
    ring
  let s := 2^(2*u)*3^(2*v+1)
  have sq : s^2=M := by
    rw [hM]; dsimp [s]; rw [mul_pow,←pow_mul,←pow_mul]
    congr 1 <;> congr 1 <;> omega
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
  obtain ⟨ur,vr⟩ := WindowBox.residual_indices shape r91 r17
  obtain ⟨i,hi,nonprime⟩ := WindowBox.composite_of_residual ub vb ur vr
  have boxs : 3*4^u*9^v=s := by
    dsimp [s]
    rw [show (4:ℕ)=2^2 by decide,show (9:ℕ)=3^2 by decide,←pow_mul,←pow_mul 3 2 v,pow_succ]
    ring
  have sqm : s*s=M := by simpa [pow_two] using sq
  apply nonprime
  interval_cases i <;> simp only [WindowBox.value,boxs,sqm] <;> assumption

#print axioms window512
end Erdos891Bounded
