import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic

/-! The square case for the 2,3-smooth neighbor in Erdős 891.
The argument uses elementary consecutive powers of 2 and 3. -/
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

/-- A square one above a mixed 2,3-smooth number can occur only through 17²=289. -/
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

/-- The four possible even 2,3-smooth predecessors of a square, allowing b=0. -/
theorem square_above_values {s a b t : ℕ} (hs : s=2^a*3^b) (ha : 0<a)
    (ht : t^2=s+1) : s=8 ∨ s=24 ∨ s=48 ∨ s=288 := by
  have hl := square_above_bound hs ha ht
  have hpos : 0<s := by rw [hs]; positivity
  have h2 : 2∣s := hs ▸ dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') _
  have avoid (q : ℕ) (hp : q.Prime) (h₂ : q≠2) (h₃ : q≠3) : ¬q∣s := by
    rw [hs]
    intro h
    rcases hp.dvd_mul.mp h with h | h
    · exact h₂ ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h))
    · exact h₃ ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h))
  have h5 := avoid 5 (by decide) (by decide) (by decide)
  have h7 := avoid 7 (by decide) (by decide) (by decide)
  have ht17 : t≤17 := by nlinarith
  interval_cases t <;> norm_num at ht <;> omega

#print axioms square_above_values
#print axioms adjacent_powers
#print axioms no_square_above
#print axioms no_square_below
end SmoothNeighbor
