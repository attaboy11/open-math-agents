import Mathlib.Data.Nat.Totient
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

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

#print axioms SevenWindow.odd_power_smooth_neighbors
