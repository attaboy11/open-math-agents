import H1Proof
import ExponentPower

/-!
# Common exponent factors force a three-prime neighbor

For centers in the nine-times-a-fourth-power case of Erdős 891, a common
factor in any of the three displayed exponent pairs gives a witness among
the three integers immediately below the center. The smooth-neighbor
classification is attaboy11's team's checked H1 proof. The square
factorization and the coprimality argument specialize its published
pointwise six-integer-window argument.
-/

namespace SevenWindow

open ArithmeticFunction Finset
open scoped ArithmeticFunction.omega

/-- A composite smooth predecessor cannot be a prime power above the
smooth-neighbor threshold. Multiplication by a coprime nonunit then gives
at least three distinct prime divisors. -/
theorem three_factors_at_smooth_pred {x y d : ℕ}
    (hx : 0 < x) (hy : 0 < y) (large : 288 < 2^x*3^y)
    (common : 1 < x.gcd y) (hd : 1 < d) (cop : d.Coprime (2^x*3^y-1)) :
    3 ≤ ω (d*(2^x*3^y-1)) := by
  let q := 2^x*3^y-1
  have qlarge : 1 < q := by dsimp [q]; omega
  have qpos := cardDistinctFactors_pos.mpr qlarge
  have dpos := cardDistinctFactors_pos.mpr hd
  have hq : 2 ≤ ω q := by
    by_contra! hq
    have hp := OMA.solution x y hx hy large q (Or.inl rfl)
      (cardDistinctFactors_eq_one_iff.mp (by omega : ω q = 1))
    have hcop := coprime_of_prime_pred_smooth hx hy hp
    have heq : x.gcd y=1 := hcop
    omega
  rw [cardDistinctFactors_mul cop]
  change 3 ≤ ω d + ω q
  omega

private lemma coprime_square_factors {s : ℕ} (large : 2 < s) (four : 4 ∣ s) :
    (s+1).Coprime (s-1) := by
  rw [Nat.Coprime]
  have d1 := Nat.gcd_dvd_left (s+1) (s-1)
  have d2 := Nat.gcd_dvd_right (s+1) (s-1)
  have d := Nat.dvd_sub d1 d2
  rw [show s+1-(s-1)=2 by omega] at d
  rcases (Nat.dvd_prime Nat.prime_two).mp d with e|e
  · exact e
  · rw [e] at d2
    omega

/-- Each of the three gcd tests has a specified witness: the predecessors
of the square center, its half, and its third give respectively M-1, M-2,
and M-3. There is no upper bound on either exponent. -/
theorem three_left_witnesses {M u v : ℕ} (large : 90000 ≤ M)
    (shape : M=9*(2^u*3^v)^4) (hu : 0 < u) :
    (1 < (2*u).gcd (2*v+1) → 3 ≤ ω (M-1)) ∧
    (1 < (4*u-1).gcd (4*v+2) → 3 ≤ ω (M-2)) ∧
    (1 < (4*u).gcd (4*v+1) → 3 ≤ ω (M-3)) := by
  have hM : M=2^(4*u)*3^(4*v+2) := by
    rw [shape,show 4*v+2=v*4+2 by omega,pow_add,mul_pow,←pow_mul,←pow_mul,Nat.mul_comm u 4]
    ring
  let s := 2^(2*u)*3^(2*v+1)
  have sq : s^2=M := by
    rw [hM]
    dsimp [s]
    rw [mul_pow,←pow_mul,←pow_mul]
    congr 1 <;> congr 1 <;> omega
  have ss : 288 < s := by
    by_contra! low
    have bd := Nat.pow_le_pow_left low 2
    omega
  have ehalf : M=2*(2^(4*u-1)*3^(4*v+2)) := by
    conv_lhs => rw [hM,show 4*u=(4*u-1)+1 by omega,pow_succ]
    ring
  have ethird : M=3*(2^(4*u)*3^(4*v+1)) := by
    rw [hM,show 4*v+2=(4*v+1)+1 by omega,pow_succ]
    ring
  refine ⟨?_,?_,?_⟩
  · intro common
    have s4 : 4 ∣ s := dvd_mul_of_dvd_left (show 2^2 ∣ 2^(2*u) from pow_dvd_pow 2 (by omega)) _
    have cp := coprime_square_factors (show 2<s by omega) s4
    have h := three_factors_at_smooth_pred (x:=2*u) (y:=2*v+1) (d:=s+1)
      (by omega) (by omega) ss common (by omega) cp
    have pair : (s+1)*(s-1)=M-1 := by rw [←sq]; simpa using (Nat.sq_sub_sq s 1).symm
    exact pair ▸ h
  · intro common
    let q := 2^(4*u-1)*3^(4*v+2)
    have eqM : M=2*q := ehalf
    have q2 : 2 ∣ q := dvd_mul_of_dvd_left (dvd_pow_self _ (by omega : 4*u-1≠0)) _
    have cp : Nat.Coprime 2 (q-1) := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
    have h := three_factors_at_smooth_pred (x:=4*u-1) (y:=4*v+2) (d:=2)
      (by omega) (by omega) (show 288<q by omega) common (by decide) cp
    have prod : 2*(q-1)=M-2 := by omega
    exact prod ▸ h
  · intro common
    let q := 2^(4*u)*3^(4*v+1)
    have eqM : M=3*q := ethird
    have q3 : 3 ∣ q := dvd_mul_of_dvd_right (dvd_pow_self _ (by omega : 4*v+1≠0)) _
    have cp : Nat.Coprime 3 (q-1) := Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)
    have h := three_factors_at_smooth_pred (x:=4*u) (y:=4*v+1) (d:=3)
      (by omega) (by omega) (show 288<q by omega) common (by decide) cp
    have prod : 3*(q-1)=M-3 := by omega
    exact prod ▸ h

theorem window_of_exponent_gcd {M u v : ℕ} (large : 90000 ≤ M)
    (shape : M=9*(2^u*3^v)^4) (hu : 0 < u)
    (common : 1 < (2*u).gcd (2*v+1) ∨
      1 < (4*u-1).gcd (4*v+2) ∨ 1 < (4*u).gcd (4*v+1)) :
    ∃ m ∈ Ico (M-3) (M+3), 3 ≤ ω m := by
  obtain ⟨h1,h2,h3⟩ := three_left_witnesses large shape hu
  rcases common with g|g|g
  · exact ⟨M-1, mem_Ico.mpr (by omega), h1 g⟩
  · exact ⟨M-2, mem_Ico.mpr (by omega), h2 g⟩
  · exact ⟨M-3, mem_Ico.mpr (by omega), h3 g⟩

end SevenWindow
