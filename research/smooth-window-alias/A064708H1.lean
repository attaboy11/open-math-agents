import OMAReductions.R_oeis_a064708_R1_H1_R1_H3_R1
import Mathlib.Data.Nat.Totient
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

/-! Perfect-power neighbors in the offset-five window of OEIS A064708.
The H1 statement and its parent proof are due to @eskrishnaram-ai (PR #111498).
The ancestor reduction is due to @EmadY (PR #20672).
The attaboy11 team supplied the elementary square classification, the odd-power
argument using the finite-group power equivalence and cube factorization, and
the application to all five shifts. -/

namespace SmoothNeighbor

private lemma four_dvd_two_pow {e : ℕ} (he : 2 ≤ e) : 4 ∣ (2:ℕ)^e :=
  pow_dvd_pow 2 he

private lemma three_even_pow_mod_eight (j : ℕ) : (3:ℕ)^(2*j) % 8=1 := by
  rw [pow_mul]
  simpa [Nat.ModEq] using ((show (3:ℕ)^2 ≡ 1 [MOD 8] by decide).pow j)

private lemma three_odd_pow_mod_eight (j : ℕ) : (3:ℕ)^(2*j+1) % 8=3 := by
  rw [pow_succ, Nat.mul_mod, three_even_pow_mod_eight]

private lemma odd_square_above_power_two {v i : ℕ} (hv : 0 < v)
    (he : v^2=2^i+1) : v ≤ 3 := by
  have hv1 : v = (v-1)+1 := by omega
  have hfac : (v+1)*(v-1)=2^i := by
    generalize v-1 = w at hv1 ⊢
    rw [hv1] at he ⊢
    nlinarith
  have hlow : v-1 ∣ 2^i := ⟨v+1,by rw [←hfac,mul_comm]⟩
  have hhigh : v+1 ∣ 2^i := ⟨v-1,hfac.symm⟩
  obtain ⟨r,_,hr⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hlow
  obtain ⟨s,_,hs⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hhigh
  by_contra! hc
  have r2 : 2 ≤ r := by
    by_contra! a
    have := Nat.pow_le_pow_right (by decide : 0<2) (show r≤1 by omega)
    simp only [pow_one] at this
    omega
  have s2 : 2 ≤ s := by
    by_contra! a
    have := Nat.pow_le_pow_right (by decide : 0<2) (show s≤1 by omega)
    simp only [pow_one] at this
    omega
  have h4r := four_dvd_two_pow r2
  have h4s := four_dvd_two_pow s2
  omega

/-- Any adjacent powers of 2 and 3 are both at most 9. Zero exponents are allowed. -/
theorem adjacent_powers {i j : ℕ} (h : (2:ℕ)^i+1=3^j ∨ 3^j+1=2^i) :
    (2:ℕ)^i ≤ 9 ∧ (3:ℕ)^j ≤ 9 := by
  by_cases i3 : 3 ≤ i
  · have h8 : 8 ∣ (2:ℕ)^i := pow_dvd_pow 2 i3
    rcases Nat.even_or_odd' j with ⟨k,rfl|rfl⟩
    · have he := three_even_pow_mod_eight k
      have heq : (2:ℕ)^i+1=3^(2*k) := by omega
      have hs : ((3:ℕ)^k)^2=2^i+1 := by rw [←pow_mul,Nat.mul_comm k 2,←heq]
      have hk := odd_square_above_power_two (by positivity) hs
      have hm := Nat.pow_le_pow_left hk 2
      omega
    · have he := three_odd_pow_mod_eight k
      omega
  · have hu := Nat.pow_le_pow_right (by decide : 0<2) (show i≤2 by omega)
    norm_num at hu
    omega

private lemma pure_three {d a b : ℕ} (hd : d ∣ 2^a*3^b) (hn : ¬2∣d) :
    ∃ j : ℕ, d=3^j := by
  have hc : d.Coprime (2^a) := ((Nat.prime_two.coprime_iff_not_dvd.mpr hn).symm).pow_right a
  obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp (hc.dvd_of_dvd_mul_left hd)
  exact ⟨j,hj⟩

private lemma pure_two {d a b : ℕ} (hd : d ∣ 2^a*3^b) (hn : ¬3∣d) :
    ∃ i : ℕ, d=2^i := by
  have hc : d.Coprime (3^b) := ((Nat.prime_three.coprime_iff_not_dvd.mpr hn).symm).pow_right b
  obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (hc.dvd_of_dvd_mul_right hd)
  exact ⟨i,hi⟩

private lemma adjacent_smooth_odd {u v a b : ℕ} (hu : u∣2^a*3^b) (hv : v∣2^a*3^b)
    (hd : u+1=v ∨ v+1=u) (odd : ¬2∣u) : u ≤ 9 ∧ v ≤ 9 := by
  obtain ⟨j,rfl⟩ := pure_three hu odd
  cases j with
  | zero => simp at hd ⊢; omega
  | succ j =>
    have h3 : 3 ∣ (3:ℕ)^(j+1) := dvd_pow_self 3 (by omega)
    obtain ⟨i,rfl⟩ := pure_two hv (by omega)
    exact (adjacent_powers (i:=i) (j:=j+1) hd.symm).symm

private lemma adjacent_smooth {u a b : ℕ} (hu : u∣2^a*3^b) (hv : (u+1)∣2^a*3^b) :
    u ≤ 8 := by
  by_cases h : 2 ∣ u
  · have hx := adjacent_smooth_odd hv hu (Or.inr rfl) (by omega)
    omega
  · have hx := adjacent_smooth_odd hu hv (Or.inl rfl) h
    omega

/-- A square one above a mixed 2,3-smooth number is at most 17²=289. -/
theorem square_above_bound {s a b t : ℕ} (hs : s=2^a*3^b) (ha : 0<a)
    (ht : t^2=s+1) : s ≤ 288 := by
  have h2 : 2∣s := hs ▸ dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') _
  have odd : t%2=1 := by
    by_contra! h
    have d : 2 ∣ t^2 := dvd_pow (show 2∣t by omega) (by decide : 2≠0)
    omega
  let u := t/2
  have htu : t=2*u+1 := by dsimp [u];omega
  have hf : s = 4*(u*(u+1)) := by
    rw [htu] at ht
    nlinarith
  have hub : u ∣ 2^a*3^b := by rw [←hs,hf]; exact dvd_mul_of_dvd_right (dvd_mul_right u _) _
  have hvb : (u+1) ∣ 2^a*3^b := by rw [←hs,hf]; exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  have hu := adjacent_smooth hub hvb
  have t17 : t ≤ 17 := by omega
  have hh := Nat.pow_le_pow_left t17 2
  omega

theorem no_square_above {s a b t : ℕ} (hs : s=2^a*3^b) (ha : 0<a)
    (large : 288<s) : t^2≠s+1 := fun ht => (not_le_of_gt large) (square_above_bound hs ha ht)

/-- A square one below a multiple of three is impossible. -/
theorem no_square_below {s a b t : ℕ} (hs : s=2^a*3^b) (hb : 0<b) : t^2+1≠s := by
  have hd : 3 ∣ s := hs ▸ dvd_mul_of_dvd_right (dvd_pow_self 3 hb.ne') _
  intro h
  have hm : t^2%3=0 ∨ t^2%3=1 := by
    rw [Nat.pow_mod]
    have := Nat.mod_lt t (by decide : 0<3)
    interval_cases ht : t%3 <;> decide
  omega

end SmoothNeighbor

namespace SevenWindow

private def cyclo (x : ℕ) := x*(x+1)+1

/-- Both non-linear factors of a cube next to a smooth number have this form.
It is odd, exceeds three once x≥2, and never vanishes modulo nine. -/
private theorem cyclo_not_dvd {x a b : ℕ} (hx : 2 ≤ x) :
    ¬ cyclo x ∣ 2^a*3^b := by
  intro hd
  have h2 : cyclo x % 2 = 1 := by
    unfold cyclo
    rw [Nat.add_mod, Nat.mul_mod, Nat.add_mod x 1]
    have hb := Nat.mod_lt x (by decide : 0<2)
    interval_cases x%2 <;> decide
  have h9 : cyclo x % 9 ≠ 0 := by
    unfold cyclo
    rw [Nat.add_mod, Nat.mul_mod, Nat.add_mod x 1]
    have hb := Nat.mod_lt x (by decide : 0<9)
    interval_cases x%9 <;> decide
  have hc : (cyclo x).Coprime (2^a) :=
    ((Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm).pow_right a
  obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp (hc.dvd_of_dvd_mul_left hd)
  have hj2 : j<2 := by
    by_contra! hge
    have h : 9 ∣ cyclo x := by rw [hj]; exact pow_dvd_pow 3 hge
    omega
  have small := Nat.pow_le_pow_right (by decide : 0<3) (show j≤1 by omega)
  unfold cyclo at hj
  norm_num at small
  nlinarith

private theorem cubes_not_smooth {y a b : ℕ} (hy : 5 ≤ y) :
    y^3 ≠ 2^a*3^b+1 ∧ y^3+1 ≠ 2^a*3^b := by
  obtain ⟨z,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show y≠0 by omega)
  constructor
  · intro he
    apply cyclo_not_dvd (a:=a) (b:=b) (x:=z+1) (by omega)
    refine ⟨z,?_⟩
    unfold cyclo
    nlinarith
  · intro he
    apply cyclo_not_dvd (a:=a) (b:=b) (x:=z) (by omega)
    refine ⟨z+2,?_⟩
    unfold cyclo
    nlinarith

/-- For a positive 2,3-smooth modulus, every kth root of unity is trivial
when k is prime to six. -/
private theorem smooth_root {a b k : ℕ} (ha : 0<a) (hb : 0<b)
    (hk : Odd k) (h3 : ¬3∣k) (z : ZMod (2^a*3^b)) (hz : z^k=1) : z=1 := by
  let M := 2^a*3^b
  have hM : 0<M := by dsimp [M]; positivity
  let : NeZero M := ⟨hM.ne'⟩
  have k2 : k.Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr (by obtain ⟨u,hu⟩:=hk;omega)).symm
  have k3 : k.Coprime 3 := (Nat.prime_three.coprime_iff_not_dvd.mpr h3).symm
  have htot : k.Coprime M.totient := by
    dsimp [M]
    rw [Nat.totient_mul (((by decide : Nat.Coprime 2 3).pow_left a).pow_right b),
      Nat.totient_prime_pow Nat.prime_two ha, Nat.totient_prime_pow Nat.prime_three hb]
    simp only [Nat.reduceSub, Nat.mul_one]
    exact (k2.pow_right _).mul_right ((k3.pow_right _).mul_right k2)
  have group : (Nat.card (ZMod M)ˣ).Coprime k := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
    exact htot.symm
  obtain ⟨u, hu⟩ := IsUnit.of_pow_eq_one hz (by obtain ⟨v,hv⟩:=hk;omega)
  have eq : u=1 := (powCoprime group).injective (by
    simp only [powCoprime_apply,one_pow]
    apply Units.ext
    simpa [hu] using hz)
  simpa [eq] using hu.symm

/-- No odd power with exponent greater than one of an integer at least five
lies one unit from a positive 2,3-smooth number involving both primes. -/
theorem odd_power_smooth_neighbors {y k a b : ℕ} (hy : 5≤y) (hbig : 1<k)
    (odd : Odd k) (ha : 0<a) (hb : 0<b) :
    y^k ≠ 2^a*3^b+1 ∧ y^k+1 ≠ 2^a*3^b := by
  by_cases hd : 3∣k
  · obtain ⟨j,rfl⟩ := hd
    rw [Nat.mul_comm 3 j,pow_mul]
    exact cubes_not_smooth (le_trans hy (Nat.le_self_pow (by omega : j≠0) y))
  let M := 2^a*3^b
  change y^k ≠ M+1 ∧ y^k+1 ≠ M
  have grow : y+1 < y^k := by
    have h := Nat.pow_le_pow_right (by omega : 0<y) (show 2≤k by omega)
    nlinarith
  constructor
  · intro he
    have eq : (y:ZMod M)^k=1 := by
      rw [←Nat.cast_pow, he]; simp
    have root := smooth_root ha hb odd hd y eq
    have hcon : y ≡ 1 [MOD M] := (ZMod.natCast_eq_natCast_iff y 1 M).mp (by simpa using root)
    have hylt : y<M := by omega
    rw [Nat.ModEq,Nat.mod_eq_of_lt hylt,Nat.mod_eq_of_lt (show 1<M by omega)] at hcon
    omega
  · intro he
    have total : (y:ZMod M)^k+1=0 := by
      rw [←Nat.cast_pow,←Nat.cast_one (R:=ZMod M),←Nat.cast_add,he]; simp
    have heq : (-(y:ZMod M))^k=1 := by rw [odd.neg_pow]; linear_combination -total
    have root := smooth_root ha hb odd hd (-(y:ZMod M)) heq
    have hv : (y:ZMod M)+1=0 := by linear_combination -root
    have dvd : M ∣ y+1 := (ZMod.natCast_eq_zero_iff (y+1) M).mp (by simpa using hv)
    have limit := Nat.le_of_dvd (by omega : 0<y+1) dvd
    omega


end SevenWindow

namespace SmoothWindow

/-- Every proper power with any natural base at least two misses both neighbors.
The lower bound on the two-adic exponent puts the smooth center beyond 288. -/
private theorem exclude_neighbors {u v m k : ℕ} (hu : 9 ≤ u) (hv : 0 < v)
    (hm : 2 ≤ m) (hk : 2 ≤ k) :
    2^u*3^v - 1 ≠ m^k ∧ 2^u*3^v + 1 ≠ m^k := by
  have large : 288 < 2^u*3^v := calc
    288 < 2^9 := by decide
    _ ≤ 2^u := Nat.pow_le_pow_right (by decide : 0<2) hu
    _ ≤ 2^u*3^v := Nat.le_mul_of_pos_right _ (by positivity)
  have two : 2 ∣ 2^u*3^v := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
  have three : 3 ∣ 2^u*3^v := dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) _
  have base_dvd : m ∣ m^k := dvd_pow_self m (by omega)
  have exclude (side : m^k = 2^u*3^v-1 ∨ m^k = 2^u*3^v+1) : False := by
    have odd_base : ¬2 ∣ m := by
      intro h
      have hd := h.trans base_dvd
      omega
    have no_three : ¬3 ∣ m := by
      intro h
      have hd := h.trans base_dvd
      omega
    have m5 : 5 ≤ m := by omega
    rcases Nat.even_or_odd k with even | odd
    · obtain ⟨j, rfl⟩ := even
      have sq : (m^j)^2 = m^(j+j) := by rw [pow_two, pow_add]
      rcases side with lo | hi
      · exact SmoothNeighbor.no_square_below (t:=m^j) (a:=u) (b:=v) rfl hv (by omega)
      · exact SmoothNeighbor.no_square_above (t:=m^j) (a:=u) (b:=v) rfl (by omega) large (by omega)
    · have h := SevenWindow.odd_power_smooth_neighbors m5 (by omega : 1<k) odd (by omega : 0<u) hv
      rcases side with lo | hi
      · exact h.2 (by omega)
      · exact h.1 hi
  exact ⟨fun e => exclude (Or.inl e.symm), fun e => exclude (Or.inr e.symm)⟩

end SmoothWindow

theorem OMA.solution : OMA.R_oeis_a064708_R1_H1_R1_H3_R1.H1 := by
  intro a b ha hb _ _ _ _ ⟨m, k, hm, hk, side⟩
  have half := SmoothWindow.exclude_neighbors (u:=a-1) (v:=b) (by omega) (by omega) hm (by omega : 2≤k)
  have third := SmoothWindow.exclude_neighbors (u:=a) (v:=b-1) (by omega) (by omega) hm (by omega : 2≤k)
  have quarter := SmoothWindow.exclude_neighbors (u:=a-2) (v:=b) (by omega) (by omega) hm (by omega : 2≤k)
  rcases side with h | h | h | h | h
  · exact half.1 h
  · exact half.2 h
  · exact third.1 h
  · exact third.2 h
  · exact quarter.1 h
