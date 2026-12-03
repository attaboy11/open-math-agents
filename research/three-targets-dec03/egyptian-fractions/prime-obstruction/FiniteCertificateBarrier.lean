import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.Tactic

/-!
An obstruction to finite divisibility tests for the precise two-certificate reduction
of the prime Erdős–Straus problem. See Elsholtz and Tao (arXiv:1107.1010),
Propositions 1.6, 1.9, and §4, for the underlying square obstruction.
The five explicit nonexceptional residue identities are from the project's upstream
Mordell-class proof (see the comment in the boundary section).
-/

-- Source: FirstSquare.lean
namespace Erdos242Obstruction

open scoped NumberTheorySymbols

/-- Every positive divisor t of (m+1)/4 has Jacobi symbol +1 at m. -/
theorem jacobi_at_four_mul_sub_one (t d m : ℕ) (h : m+1=4*t*d) :
    J((t:ℤ) | m) = 1 := by
  induction t using Nat.strong_induction_on generalizing d with
  | h t ih =>
    have ht : t ≠ 0 := by rintro rfl; simp at h
    have hmd : m+1=4*(t*d) := by rw [h]; ring
    have hm4 : m%4=3 := by omega
    have hm2 : m%2=1 := by omega
    have hmodd := Nat.odd_iff.mpr hm2
    by_cases ht2 : t%2=0
    · let u := t/2
      have hu : t=2*u := by dsimp [u]; omega
      have hul : u<t := by dsimp [u]; omega
      have hsmall : m+1=4*u*(2*d) := by rw [h, hu]; ring
      have hu8 : m+1=8*(u*d) := by rw [hsmall]; ring
      have hm8 : m%8=7 := by omega
      have sym2 : J(2 | m)=1 := by
        rw [jacobiSym.at_two hmodd, ZMod.χ₈_nat_eq_if_mod_eight]
        simp [hm8,hm2]
      have symu := ih u hul (2*d) hsmall
      rw [hu, Nat.cast_mul, Nat.cast_ofNat, jacobiSym.mul_left, sym2, symu, one_mul]
    · have hto : Odd t := Nat.odd_iff.mpr (by omega)
      have me : (m:ℤ) ≡ -1 [ZMOD (t:ℤ)] := by
        apply Int.modEq_iff_dvd.mpr
        refine ⟨-(4*(d:ℤ)),?_⟩
        have hz : (m:ℤ)+1=4*(t:ℤ)*d := by exact_mod_cast h
        linarith only [hz]
      have negchar := jacobiSym.mod_left' me
      rw [jacobiSym.at_neg_one hto] at negchar
      rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hto) with h1|h3
      · rw [jacobiSym.quadratic_reciprocity_one_mod_four h1 hmodd, negchar,
            ZMod.χ₄_nat_one_mod_four h1]
      · rw [jacobiSym.quadratic_reciprocity_three_mod_four h3 hm4, negchar,
            ZMod.χ₄_nat_three_mod_four h3, neg_neg]

/-- No square, including an even one, admits the first certificate in the assigned disjunction. -/
theorem square_not_first (n a c d : ℕ) (ha : 0<a) (hc : 0<c) (hd : 0<d) :
    ¬ 4*a*c*d-1 ∣ c*n^2+a := by
  let m := 4*a*c*d-1
  have hpos : 0<4*a*c*d := by positivity
  have hm : m+1=4*(a*c)*d := by dsimp [m]; rw [Nat.sub_add_cancel (by omega)]; ring
  have odd_aux : m+1=4*(a*c*d) := by rw [hm]; ring
  have h4 : m % 4=3 := by omega
  have hodd : Odd m := Nat.odd_iff.mpr (by omega)
  intro divides
  change m ∣ c*n^2+a at divides
  obtain ⟨k,hk⟩ := divides
  have he : (c:ℤ)*n^2+a=(m:ℤ)*k := by exact_mod_cast hk
  have hcon : ((c:ℤ)*n)^2 ≡ -((a*c:ℕ):ℤ) [ZMOD (m:ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-((c:ℤ)*k),?_⟩
    push_cast
    linear_combination - (c:ℤ) * he
  have congr := jacobiSym.mod_left' hcon
  rw [jacobiSym.pow_left, jacobiSym.neg _ hodd, ZMod.χ₄_nat_three_mod_four h4,
      jacobi_at_four_mul_sub_one (a*c) d m hm] at congr
  nlinarith [sq_nonneg (J((c:ℤ)*n | m))]

/-- Each represented residue class for a fixed first-branch template is a quadratic nonresidue. -/
theorem first_square_residue_impossible {p n a c d : ℕ} (ha : 0<a) (hc : 0<c) (hd : 0<d)
    (hw : 4*a*c*d-1 ∣ c*p+a) : ¬ p ≡ n^2 [MOD 4*a*c*d-1] := by
  intro hm
  exact square_not_first n a c d ha hc hd (Nat.modEq_zero_iff_dvd.mp
    (((hm.mul_left c).add_right a).symm.trans (Nat.modEq_zero_iff_dvd.mpr hw)))

end Erdos242Obstruction

-- Source: SecondSquare.lean
open scoped NumberTheorySymbols
namespace Erdos242Obstruction

/-- If s is odd and is minus an odd square modulo 4d, the character (d/s) is nonnegative. -/
theorem jacobi_of_neg_square_mod {d s n : ℕ} (hd : 0 < d) (hs : Odd s) (hn : Odd n)
    (h : 4*d ∣ n^2+s) : 0 ≤ J((d : ℤ) | s) := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨u, hu⟩ : ∃ u : ℕ, u+1 = 4*d := ⟨4*d-1, by omega⟩
  have huodd : Odd u := Nat.odd_iff.mpr (by omega)
  have hui : (u : ℤ)+1 = 4*(d : ℤ) := by exact_mod_cast hu
  have hti : (n : ℤ)^2+s = 4*(d : ℤ)*t := by exact_mod_cast ht
  have hmod : s ≡ u*n^2 [MOD 4*d] := by
    apply Nat.modEq_iff_dvd.mpr
    refine ⟨(n : ℤ)^2 - t, ?_⟩
    push_cast
    linear_combination (n : ℤ)^2 * hui - hti
  have quadr : ((d : ℤ) % u) = (2*(d : ℤ))^2 % u := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨(d : ℤ), ?_⟩
    linear_combination -(d : ℤ) * hui
  have hnonneg : 0 ≤ J((d : ℤ) | u) := by
    rw [jacobiSym.mod_left' quadr, jacobiSym.pow_left]
    exact sq_nonneg _
  have huN : u ≠ 0 := huodd.pos.ne'
  have hnN : n^2 ≠ 0 := pow_ne_zero _ hn.pos.ne'
  calc
    0 ≤ J((d : ℤ) | u) * J((d : ℤ) | n)^2 := mul_nonneg hnonneg (sq_nonneg _)
    _ = J((d : ℤ) | u*n^2) := by rw [jacobiSym.mul_right' _ huN hnN, jacobiSym.pow_right]
    _ = J((d : ℤ) | s) := by
      rw [jacobiSym.mod_right' d (huodd.mul (hn.pow)), jacobiSym.mod_right' d hs]
      exact congrArg (jacobiSym (d : ℤ)) hmod.symm

/-- The second divisibility alternative in the reduction cannot hold with a square in place of p. -/
theorem second_square_impossible {c d k s n : ℕ} (hd : 0 < d)
    (hks : k*s = 4*c*c*d+1) : ¬ 4*c*d ∣ n^2+s := by
  intro h
  have hs : Odd s := (Nat.odd_mul.mp (show Odd (k*s) by
    rw [hks]
    exact ⟨2*c*c*d, by ring⟩)).2
  have h4d : 4*d ∣ n^2+s := dvd_trans (show 4*d ∣ 4*c*d from ⟨c,by ring⟩) h
  have by4 : 4 ∣ n^2+s := dvd_trans (dvd_mul_right 4 d) h4d
  have h4 := Nat.modEq_zero_iff_dvd.mpr by4
  change (n^2+s)%4=0%4 at h4
  rw [Nat.add_mod, Nat.pow_mod] at h4
  have hs2 := Nat.odd_iff.mp hs
  have hres : s%4=3 ∧ n%2=1 := by
    have hlt := Nat.mod_lt n (by decide : 0<4)
    interval_cases hm : n%4 <;> simp at h4 <;> omega
  have hpos := jacobi_of_neg_square_mod hd hs (Nat.odd_iff.mpr hres.2) h4d
  have hksi : (k : ℤ)*s = 4*c*c*d+1 := by exact_mod_cast hks
  have hmod : (-(2*(c : ℤ))^2 * (d : ℤ)) % s = (1 : ℤ) % s := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨(k : ℤ), ?_⟩
    linear_combination -hksi
  have hOne := jacobiSym.mod_left' hmod
  rw [jacobiSym.one_left, jacobiSym.mul_left, jacobiSym.neg _ hs,
    ZMod.χ₄_nat_three_mod_four hres.1, jacobiSym.pow_left] at hOne
  have hab := mul_nonneg (sq_nonneg (jacobiSym (2*(c : ℤ)) s)) hpos
  nlinarith

/-- The residue class selected by a valid second-branch template contains no square. -/
theorem second_square_residue_impossible {c d k s p n : ℕ} (hd : 0 < d)
    (hks : k*s = 4*c*c*d+1) (hp : 4*c*d ∣ p+s) : ¬ p ≡ n^2 [MOD 4*c*d] := by
  intro hm
  exact second_square_impossible hd hks (Nat.modEq_zero_iff_dvd.mp
    ((hm.add_right s).symm.trans (Nat.modEq_zero_iff_dvd.mpr hp)))

end Erdos242Obstruction

-- Source: SquareGuards.lean
namespace Erdos242SquareGuards

/-- A divisor of a primitive sum of two squares cannot be 3 modulo 4. -/
theorem no_three_divisor {a b q : ℕ} (hc : a.Coprime b) (hq : q % 4 = 3) :
    ¬q ∣ a^2 + b^2 := by
  intro hd
  have hs := ZMod.isSquare_neg_one_of_eq_sq_add_sq_of_coprime rfl hc
  obtain ⟨x, y, hxy⟩ :=
    Nat.eq_sq_add_sq_of_isSquare_mod_neg_one (ZMod.isSquare_neg_one_of_dvd hd hs)
  have h : (q : ZMod 4) = ((3 : ℕ) : ZMod 4) :=
    (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (by simpa using hq)
  rw [hxy, Nat.cast_add, Nat.cast_pow, Nat.cast_pow] at h
  exact (by decide : ∀ x y : ZMod 4, x^2+y^2 ≠ 3) x y h

/-- This family satisfies all three arithmetic guards of H2 separately from primality. -/
theorem square_guards (k : ℕ) :
    let p := (120*k+7)^2
    p % 24 = 1 ∧ p % 5 = 4 ∧
    ∀ q : ℕ, q % 4 = 3 → ¬q ∣ p+1 ∧ ¬q ∣ p+4 := by
  dsimp only
  have hr : ∀ m : ℕ, 0 < m → 120 % m = 0 →
      (120*k+7)^2 % m = 7^2 % m := by
    intro m hm h
    rw [Nat.pow_mod, Nat.add_mod, Nat.mul_mod, h]
    simpa only [Nat.zero_mul, Nat.zero_mod, Nat.zero_add, Nat.mod_mod] using
      (Nat.pow_mod 7 2 m).symm
  refine ⟨(hr 24 (by decide) (by decide)).trans (by decide),
    (hr 5 (by decide) (by decide)).trans (by decide), ?_⟩
  intro q hq
  refine ⟨?_, ?_⟩
  · simpa using no_three_divisor (a := 120*k+7) (b := 1) (by simp) hq
  · have hcop : (120*k+7).Coprime 2 := Nat.coprime_two_right.mpr ⟨60*k+3, by omega⟩
    simpa using no_three_divisor hcop hq

end Erdos242SquareGuards

-- Source: Boundary.lean
/-!
The five integer identities are taken from the merged proof
`proofs/Erdos242.erdos_242.R1.H1.R1.H2.lean`. Their common multiple
immediately gives the left branch of the newer registered disjunction.
-/
namespace Erdos242Obstruction

theorem first_of_three_term_line {p a b c d : ℕ}
    (h : c*p+a+b=4*a*b*c*d) (ha : 0<a) (hc : 0<c) (hd : 0<d) :
    4*a*c*d-1 ∣ c*p+a := by
  have hpos : 0<4*a*c*d := by positivity
  refine ⟨b,?_⟩
  have h' : c*p+a+b=(4*a*c*d)*b := by rw [h]; ring
  have h'' : (4*a*c*d-1+1)*b = (4*a*c*d)*b := by rw [Nat.sub_add_cancel (by omega)]
  rw [Nat.add_mul, one_mul] at h''
  omega

private theorem small_cover (r : ℕ) (hr : r<840) (h24 : r%24=1) (h5 : r%5≠1)
    (h50 : r%5≠0) (h70 : r%7≠0) (hex : r≠169 ∧ r≠289 ∧ r≠529) :
    r%84=73 ∨ r%40=33 ∨ r%20=17 ∨ r%56=41 ∨ r%168=145 := by
  let t := r/24
  have ht : t<35 := by dsimp [t]; omega
  have he : r=24*t+1 := by dsimp [t]; omega
  clear_value t
  subst r
  interval_cases t <;> norm_num at *

/-- All prime inputs outside the three surviving Mordell classes take the first branch. -/
theorem first_outside_three (p : ℕ) (hp : p.Prime) (h24 : p%24=1) (h5 : p%5≠1)
    (hex : p%840≠169 ∧ p%840≠289 ∧ p%840≠529) :
    ∃ a c d : ℕ, 0<a ∧ 0<c ∧ 0<d ∧ 4*a*c*d-1 ∣ c*p+a := by
  have hn : 21<p := by have := hp.two_le; omega
  have h5' : p%5≠0 := by
    intro h
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h) with a|a <;> omega
  have h7' : p%7≠0 := by
    intro h
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h) with a|a <;> omega
  have cover : p%84=73 ∨ p%40=33 ∨ p%20=17 ∨ p%56=41 ∨ p%168=145 := by
    have hh := small_cover (p%840) (Nat.mod_lt _ (by decide))
      (by simpa [Nat.mod_mod_of_dvd p (by decide : 24∣840)] using h24)
      (by simpa [Nat.mod_mod_of_dvd p (by decide : 5∣840)] using h5)
      (by simpa [Nat.mod_mod_of_dvd p (by decide : 5∣840)] using h5')
      (by simpa [Nat.mod_mod_of_dvd p (by decide : 7∣840)] using h7') hex
    simpa only [Nat.mod_mod_of_dvd p (by decide : 84∣840),
      Nat.mod_mod_of_dvd p (by decide : 40∣840), Nat.mod_mod_of_dvd p (by decide : 20∣840),
      Nat.mod_mod_of_dvd p (by decide : 56∣840), Nat.mod_mod_of_dvd p (by decide : 168∣840)] using hh
  rcases cover with h|h|h|h|h
  · refine ⟨1,2,(p+11)/84,by decide,by decide,by omega,?_⟩
    apply first_of_three_term_line (b:=21) <;> omega
  · refine ⟨2,1,(p+7)/40,by decide,by decide,by omega,?_⟩
    apply first_of_three_term_line (b:=5) <;> omega
  · refine ⟨1,2,(p+3)/20,by decide,by decide,by omega,?_⟩
    apply first_of_three_term_line (b:=5) <;> omega
  · refine ⟨1,1,(p+15)/56,by decide,by decide,by omega,?_⟩
    apply first_of_three_term_line (b:=14) <;> omega
  · refine ⟨2,1,(p+23)/168,by decide,by decide,by omega,?_⟩
    apply first_of_three_term_line (b:=21) <;> omega

end Erdos242Obstruction

-- Source: FiniteBarrier.lean
namespace Erdos242Obstruction

/-- A single square class models arbitrarily large primes at all moduli up to the bound. -/
theorem primes_in_square_class (B m a : ℕ) (hm : 0<m) (ha : a.Coprime m) :
    ∃ t : ℕ, t.Prime ∧ t ≡ a [MOD m] ∧
      ∀ N : ℕ, ∃ p > N, p.Prime ∧ p ≡ t^2 [MOD m] ∧
        ∀ m : ℕ, 0 < m → m ≤ B → p ≡ t^2 [MOD m] := by
  let L := m * B.factorial
  have hL : 0 < L := Nat.mul_pos hm (Nat.factorial_pos B)
  obtain ⟨t,ht,htp,ht7⟩ := Nat.forall_exists_prime_gt_and_modEq L
    hm.ne' ha
  have htL : (t^2).Coprime L := (Nat.coprime_of_lt_prime hL.ne' ht htp).pow_left 2
  refine ⟨t,htp,ht7,?_⟩
  intro N
  obtain ⟨p, hpN, hpp, he⟩ := Nat.forall_exists_prime_gt_and_modEq N hL.ne' htL
  refine ⟨p,hpN,hpp,he.of_dvd (dvd_mul_right m _),?_⟩
  intro q hq hB
  exact he.of_dvd ((Nat.dvd_factorial hq hB).trans (dvd_mul_left _ _))

/-- For each bound the two exact certificate families with modulus at most that bound fail on
arbitrarily large primes. The same primes pass every divisor guard whose tested divisor is
within that bound. -/
theorem arbitrarily_large_primes_escape_finite_tests (B N r : ℕ)
    (hr : r=169 ∨ r=289 ∨ r=529) :
    ∃ p > N, p.Prime ∧ p%840=r ∧ p%24=1 ∧ p%5=4 ∧
    (∀ q ≤ B, q%4=3 → ¬q ∣ p+1 ∧ ¬q ∣ p+4) ∧
    (∀ a c d : ℕ, 0<a → 0<c → 0<d → 4*a*c*d-1 ≤ B →
        ¬ 4*a*c*d-1 ∣ c*p+a) ∧
    (∀ c d k s : ℕ, 0<c → 0<d → k*s=4*c*c*d+1 → 4*c*d ≤ B →
        ¬ 4*c*d ∣ p+s) := by
  obtain ⟨a,ha,ha7,har⟩ : ∃ a : ℕ, a.Coprime 840 ∧ a%120=7 ∧ a^2%840=r := by
    rcases hr with rfl|rfl|rfl
    · exact ⟨127,by decide,by decide,by decide⟩
    · exact ⟨367,by decide,by decide,by decide⟩
    · exact ⟨247,by decide,by decide,by decide⟩
  obtain ⟨t,_,ht,hp⟩ := primes_in_square_class B 840 a (by decide) ha
  obtain ⟨p,hN,prime,h840,agree⟩ := hp N
  have hts : t=120*(t/120)+7 := by
    have h120 := ht.of_dvd (by decide : 120∣840)
    change t%120=a%120 at h120
    omega
  obtain ⟨h24,h5,hguard⟩ := Erdos242SquareGuards.square_guards (t/120)
  rw [← hts] at h24 h5 hguard
  have h24' : p ≡ t^2 [MOD 24] := h840.of_dvd (by decide)
  have h5' : p ≡ t^2 [MOD 5] := h840.of_dvd (by decide)
  have hres := h840.trans (ht.pow 2)
  change p%840=a^2%840 at hres
  change p%24=t^2%24 at h24'
  change p%5=t^2%5 at h5'
  refine ⟨p,hN,prime,hres.trans har,h24'.trans h24,h5'.trans h5,?_,?_,?_⟩
  · intro q hq h3
    have eq := agree q (by omega) hq
    have h := hguard q h3
    refine ⟨fun h1 => h.1 (((eq.add_right 1).dvd_iff (dvd_refl q)).mp h1), ?_⟩
    exact fun h4 => h.2 (((eq.add_right 4).dvd_iff (dvd_refl q)).mp h4)
  · intro a c d ha hc hd hB hw
    have hpos : 0<a*c*d := by positivity
    have hmul : 4*a*c*d = 4*(a*c*d) := by ring
    exact first_square_residue_impossible ha hc hd hw (agree _ (by omega) hB)
  · intro c d k s hc hd hk hB hw
    exact second_square_residue_impossible hd hk hw (agree _ (by positivity) hB)

end Erdos242Obstruction
