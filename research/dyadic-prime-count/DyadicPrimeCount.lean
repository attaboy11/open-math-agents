import Std

/-!
# Distinct prime divisors of 2^(3^k) + 1

A Lean 4 formalization of Andreescu and Andrica, *Number Theory: Structures,
Examples, and Problems*, Problem 9.1.5, with a strengthened bound at k ≥ 7.
The explicit primes in the two additional certificates were listed in
Left to Solve research notes #355909 and #369868 by @Denyven.
The public results are `classical_bound`, `strengthened_bound`, and
`strengthened_bound_of_seed_dvd` in namespace `DyadicLayers`.
-/

/-! ## Successive cubic factors -/

namespace DyadicLayers

/-- The base at level j in the sequence of successive cubic factorizations. -/
def base (j : Nat) : Nat := 2 ^ (3 ^ j)

/-- Cofactor after removing the previous binary seed and one factor of three. -/
def cofactor (x : Nat) : Nat := (x * x - x + 1) / 3

theorem base_succ (j : Nat) : base (j+1) = base j ^ 3 := by
  unfold base
  rw [Nat.pow_succ 3 j, Nat.pow_mul]

theorem base_succ_mod (j : Nat) : base (j+1) % 12 = 8 := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [base_succ, Nat.pow_mod, ih]

theorem layer_properties {x : Nat} (hx : x % 12 = 8) :
    cofactor x % 4 = 3 ∧ x ^ 3 + 1 = (x+1) * 3 * cofactor x ∧
    Nat.gcd (cofactor x) (x+1) = 1 := by
  let t := x / 12
  have form : x = 12*t + 8 := by dsimp [t]; omega
  have helper : x * x = (x+1)*(12*t+6) + x + 2 := by
    rw [form]
    grind
  have repr : cofactor x = (x+1)*(4*t+2)+1 := by
    unfold cofactor
    rw [helper, Nat.add_assoc, Nat.add_comm x 2, ← Nat.add_assoc, Nat.add_sub_cancel]
    have h : (x+1)*(12*t+6) + 2 + 1 = 3*((x+1)*(4*t+2)+1) := by grind
    rw [h]
    simp
  refine ⟨?_, ?_, ?_⟩
  · rw [repr, form]
    simp [Nat.add_mod, Nat.mul_mod]
  · rw [repr, form]
    simp [Nat.pow_succ]
    grind
  · simp [repr]

theorem dyadic_layer (j : Nat) :
    cofactor (base (j+1)) % 4 = 3 ∧
    base (j+2) + 1 = (base (j+1)+1) * 3 * cofactor (base (j+1)) ∧
    Nat.gcd (cofactor (base (j+1))) (base (j+1)+1) = 1 := by
  rw [base_succ (j+1)]
  exact layer_properties (base_succ_mod j)

theorem layer (j : Nat) (hj : 1 ≤ j) :
    ∃ D : Nat, D % 4 = 3 ∧
      2^(3^(j+1))+1 = (2^(3^j)+1)*3*D ∧
      Nat.gcd D (2^(3^j)+1) = 1 := by
  cases j with
  | zero => omega
  | succ i => exact ⟨cofactor (base (i+1)), dyadic_layer i⟩

end DyadicLayers

/-! ## Primes in the class 3 modulo 4 -/

namespace DyadicLayers

/-- Elementary divisor characterization of a prime natural number. -/
def IsPrime (q : Nat) : Prop :=
  2 ≤ q ∧ ∀ d, d ∣ q → d = 1 ∨ d = q

private theorem three_mod_four_factor {d k : Nat} (h : (d * k) % 4 = 3) :
    d % 4 = 3 ∨ k % 4 = 3 := by
  rw [Nat.mul_mod] at h
  have hd : d % 4 = 0 ∨ d % 4 = 1 ∨ d % 4 = 2 ∨ d % 4 = 3 := by omega
  have hk : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases hd with h0 | h1 | h2 | h3 <;> rcases hk with k0 | k1 | k2 | k3 <;> simp_all

/-- A natural number congruent to 3 modulo 4 has a prime divisor in that class. -/
theorem prime_dvd_of_three_mod_four (n : Nat) (h : n % 4 = 3) :
    ∃ q, IsPrime q ∧ q % 4 = 3 ∧ q ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    classical
    by_cases hp : IsPrime n
    · exact ⟨n, hp, h, Nat.dvd_refl _⟩
    have large : 2 ≤ n := by omega
    have composite : ∃ d, d ∣ n ∧ d ≠ 1 ∧ d ≠ n := by
      apply Classical.byContradiction
      intro noFactor
      apply hp
      refine ⟨large, fun d hd => ?_⟩
      by_cases h1 : d = 1
      · exact Or.inl h1
      · exact Or.inr (Classical.byContradiction fun hn => noFactor ⟨d, hd, h1, hn⟩)
    obtain ⟨d, hd, dne, dproper⟩ := composite
    obtain ⟨k, eqn⟩ := hd
    have nd : d ∣ n := ⟨k, eqn⟩
    have nk : k ∣ n := ⟨d, eqn.trans (Nat.mul_comm d k)⟩
    have dl : d < n := by have := Nat.le_of_dvd (by omega) nd; omega
    have kn : k ≠ 0 := by rintro rfl; simp at eqn; omega
    have dnz : d ≠ 0 := by rintro rfl; simp at eqn; omega
    have kl : k < n := by
      rw [eqn]
      simpa using Nat.mul_lt_mul_of_pos_right (show 1 < d by omega) (show 0 < k by omega)
    rcases three_mod_four_factor (eqn ▸ h) with dl3 | kl3
    · obtain ⟨q, hq, hq3, hqd⟩ := ih d dl dl3
      exact ⟨q, hq, hq3, Nat.dvd_trans hqd nd⟩
    · obtain ⟨q, hq, hq3, hqk⟩ := ih k kl kl3
      exact ⟨q, hq, hq3, Nat.dvd_trans hqk nk⟩

end DyadicLayers

/-! ## Counting distinct primes across layers -/

namespace DyadicLayers

/-- At height k+1 the seed has at least k+1 distinct prime divisors congruent to 3 modulo 4. -/
theorem seed_prime_count (k : Nat) :
    ∃ ps : List Nat, ps.Nodup ∧ ps.length = k+1 ∧
      ∀ p ∈ ps, IsPrime p ∧ p % 4 = 3 ∧ p ∣ 2^(3^(k+1))+1 := by
  induction k with
  | zero =>
    refine ⟨[3], by simp, rfl, ?_⟩
    intro p hp
    have e : p = 3 := by simpa using hp
    subst p
    refine ⟨⟨by decide, ?_⟩, rfl, by decide⟩
    intro d hd
    have bound := Nat.le_of_dvd (by decide : 0 < 3) hd
    have c : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases c with rfl | rfl | rfl | rfl <;> simp_all
  | succ k ih =>
    obtain ⟨ps, nodup, len, props⟩ := ih
    obtain ⟨D, residue, eqn, coprime⟩ := layer (k+1) (by omega)
    obtain ⟨q, prime, mod4, qD⟩ := prime_dvd_of_three_mod_four D residue
    have fresh : q ∉ ps := by
      intro hm
      have h := Nat.dvd_gcd qD (props q hm).2.2
      rw [coprime] at h
      have := Nat.eq_one_of_dvd_one h
      omega
    refine ⟨q :: ps, List.nodup_cons.mpr ⟨fresh, nodup⟩, by simp [len], ?_⟩
    intro p hp
    rw [List.mem_cons] at hp
    rw [eqn]
    rcases hp with rfl | hp
    · exact ⟨prime, mod4, Nat.dvd_trans qD (Nat.dvd_mul_left _ _)⟩
    · obtain ⟨hpr, hr, hd⟩ := props p hp
      exact ⟨hpr, hr, Nat.dvd_trans (Nat.dvd_trans hd (Nat.dvd_mul_right _ _)) (Nat.dvd_mul_right _ _)⟩

private theorem dvd_odd_power_add_one (x t : Nat) (pos : 0 < x) :
    x+1 ∣ x^(2*t+1)+1 := by
  induction t with
  | zero => simp
  | succ t ih =>
    let y := x^(2*t+1)
    have eqn : x^(2*(t+1)+1)+1 = (y+1) + (x+1)*(y*(x-1)) := by
      have expo : 2*(t+1)+1 = (2*t+1)+2 := by omega
      rw [expo, Nat.pow_add]
      change y*x^2+1 = _
      obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : x ≠ 0)
      simp [Nat.pow_succ]
      grind
    rw [eqn]
    exact Nat.dvd_add ih (Nat.dvd_mul_right _ _)

end DyadicLayers

/-! ## A paired-product congruence modulo 8k+7 -/

namespace GaussTwo

def fac : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fac n

def doubled (n : Nat) : Nat := 2 ^ n * fac n

def oddProduct : Nat → Nat
  | 0 => 1
  | n+1 => (2*n+1) * oddProduct n

theorem doubled_succ (n : Nat) : doubled (n+1) = (2*(n+1))*doubled n := by
  simp [doubled, fac, Nat.pow_succ, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]

theorem split_fac (b : Nat) : fac (2*b+1) = oddProduct (b+1) * doubled b := by
  induction b with
  | zero => decide
  | succ b ih =>
    rw [show 2*(b+1)+1 = (2*b+1)+1+1 by omega, fac, fac, ih, doubled_succ]
    conv => rhs; rw [oddProduct]
    have h : 2*b+1+1 = 2*(b+1) := by omega
    have h' : 2*b+1+1+1 = 2*(b+1)+1 := by omega
    rw [h',h]
    ac_rfl

theorem mirror_pair (r s u : Nat) :
    ((s+u)*(r+u))%(r+s+u) = (r*s)%(r+s+u) := by
  have h : (s+u)*(r+u) = r*s + (r+s+u)*u := by grind
  rw [h, Nat.add_mul_mod_self_left]

theorem mul_congr (a b c p : Nat) (h : a%p = b%p) : (a*c)%p = (b*c)%p := by
  rw [Nat.mul_mod a, Nat.mul_mod b, h]

theorem strip_pairs (k j : Nat) (hj : j ≤ k+1) :
    doubled (4*k+3) % (8*k+7) =
      (oddProduct (2*j)*doubled (4*k+3-2*j)) % (8*k+7) := by
  induction j with
  | zero => simp [oddProduct]
  | succ j ih =>
    rw [ih (by omega)]
    let t := 4*k+3-2*(j+1)
    let r := 4*j+1
    let s := 4*j+3
    let u := 8*(k-j)+3
    have hx : 2*(t+2)=s+u := by dsimp [s,t,u]; omega
    have hy : 2*(t+1)=r+u := by dsimp [r,t,u]; omega
    have hp : 8*k+7=r+s+u := by dsimp [r,s,u]; omega
    have hpairs : (2*(t+2)*(2*(t+1)))%(8*k+7)=(r*s)%(8*k+7) := by
      rw [hx,hy,hp]; exact mirror_pair r s u
    have h1 : 4*k+3-2*j=t+2 := by dsimp [t]; omega
    have h2 : oddProduct (2*(j+1)) = s*r*oddProduct (2*j) := by
      rw [show 2*(j+1) = 2*j+1+1 by omega, oddProduct, oddProduct]
      have h3 : 2*(2*j+1)+1=s := by dsimp [s]; omega
      have h4 : 2*(2*j)+1=r := by dsimp [r]; omega
      rw [h3,h4,Nat.mul_assoc]
    change _ = (oddProduct (2*(j+1))*doubled t) % _
    rw [h1, doubled_succ (t+1), doubled_succ t, h2]
    have hm := mul_congr _ _ (oddProduct (2*j)*doubled t) _ hpairs
    simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hm

theorem product_congruence (k : Nat) :
    ((2^(4*k+3))*fac (4*k+3))%(8*k+7) = fac (4*k+3)%(8*k+7) := by
  change doubled _ % _ = _
  rw [strip_pairs k (k+1) (by omega)]
  rw [show 4*k+3-2*(k+1)=2*k+1 by omega]
  conv => rhs; rw [show 4*k+3=2*(2*k+1)+1 by omega,split_fac]
  rw [show 2*(k+1)=2*k+1+1 by omega]

end GaussTwo

/-! ## Excluding prime divisors congruent to 7 modulo 8 -/

namespace DyadicLayers

theorem cancel_factor {p x F : Nat} (hp : 1 < p) (hx : 0 < x)
    (hF : p.Coprime F) (h : (x * F) % p = F % p) : x % p = 1 := by
  obtain ⟨u,v,eq⟩ := Nat.mod_eq_mod_iff.mp h
  have hd : p ∣ (x-1)*F := by
    rw [Nat.sub_mul, Nat.one_mul, show x*F-F = v*p-u*p by omega]
    exact Nat.dvd_sub (Nat.dvd_mul_left _ _) (Nat.dvd_mul_left _ _)
  obtain ⟨k,hk⟩ := hF.dvd_of_dvd_mul_right hd
  rw [show x = 1 + k*p by rw [Nat.mul_comm] at hk; omega]
  simpa using Nat.mod_eq_of_lt hp

/-- An element of odd order modulo p cannot generate -1 modulo p. -/
theorem seed_impossible {p m : Nat} (hp : 2 < p) (hm : m % 2 = 1)
    (heuler : 2^m % p = 1) (a : Nat) : ¬ p ∣ 2^a+1 := by
  intro hd
  obtain ⟨t,ht⟩ : ∃ t, m = 2*t+1 := ⟨m/2, by omega⟩
  have hm1 : (1 : Nat) % p = 1 := Nat.mod_eq_of_lt (by omega)
  have big : (2^a)^m % p = 1 := by
    rw [← Nat.pow_mul, Nat.mul_comm a m, Nat.pow_mul, Nat.pow_mod, heuler]
    simpa using hm1
  have div := Nat.dvd_trans hd (dvd_odd_power_add_one _ t (Nat.pow_pos (by decide : 0 < 2)))
  rw [← ht] at div
  have res := (Nat.mod_eq_sub_iff (by decide : 0 < 1) (show 1 ≤ p by omega)).mpr div
  omega

end DyadicLayers
namespace DyadicLayers

/-- A prime modulus is coprime to the factorial of every smaller number. -/
theorem factorial_coprime {q m : Nat} (hp : IsPrime q) (hm : m < q) :
    Nat.Coprime q (GaussTwo.fac m) := by
  induction m with
  | zero => exact Nat.coprime_one_right _
  | succ m ih =>
    have hc : Nat.Coprime q (m+1) := by
      rcases hp.2 (q.gcd (m+1)) (Nat.gcd_dvd_left _ _) with small | eqmod
      · exact small
      · have hd := Nat.gcd_dvd_right q (m+1)
        rw [eqmod] at hd
        have := Nat.le_of_dvd (Nat.succ_pos m) hd
        omega
    exact hc.mul_right (ih (by omega))

end DyadicLayers
namespace DyadicLayers

/-- A prime congruent to seven modulo eight cannot divide any binary seed. -/
theorem seven_excluded {p : Nat} (hp : IsPrime p) (h7 : p%8=7) (a : Nat) :
    ¬ p ∣ 2^a+1 := by
  let k := p/8
  have hform : p = 8*k+7 := by dsimp [k]; omega
  have big : 2 < p := by omega
  have small : 4*k+3 < p := by omega
  have congr := GaussTwo.product_congruence k
  rw [← hform] at congr
  have value := cancel_factor (by omega : 1 < p) (Nat.pow_pos (by decide : 0 < 2))
    (factorial_coprime hp small) congr
  exact seed_impossible big (by omega : (4*k+3)%2 = 1) value a

end DyadicLayers

/-! ## Two layers with additional certified primes -/

namespace DyadicLayers

/-- Square-root trial division with an explicit bound. -/
private theorem prime_of_trial (n b : Nat) (hn : 2 ≤ n) (bound : n < (b+2)*(b+2))
    (trials : (List.range b).all (fun i => n % (i+2) != 0) = true) : IsPrime n := by
  refine ⟨hn, ?_⟩
  intro d hd
  by_cases one : d = 1
  · exact Or.inl one
  · right
    obtain ⟨k, hk⟩ := hd
    by_cases kone : k = 1
    · simpa [kone] using hk.symm
    · have dk : 2 ≤ d := by
        have nz : d ≠ 0 := by rintro rfl; simp at hk; omega
        omega
      have kk : 2 ≤ k := by
        have nz : k ≠ 0 := by rintro rfl; simp at hk; omega
        omega
      have noSmall {x : Nat} (hx : 2 ≤ x) (xd : x ∣ n) : b+2 ≤ x := by
        apply Classical.byContradiction
        intro notLarge
        have hi : x-2 < b := by omega
        have h := List.all_eq_true.mp trials (x-2) (List.mem_range.mpr hi)
        simp [Nat.sub_add_cancel hx, Nat.mod_eq_zero_of_dvd xd] at h
      have dLarge := noSmall dk (show d ∣ n from ⟨k, hk⟩)
      have kLarge := noSmall kk (show k ∣ n from ⟨d, hk.trans (Nat.mul_comm _ _)⟩)
      have bad := Nat.mul_le_mul dLarge kLarge
      omega

private theorem three_from_residual (d p q : Nat) (hp : IsPrime p) (hq : IsPrime q)
    (hne : p ≠ q) (hp3 : p % 4 = 3) (hq3 : q % 4 = 3)
    (split : d = (p*q)*(d/(p*q)))
    (mod4 : (d/(p*q)) % 4 = 3)
    (cop : ¬ p ∣ d/(p*q)) (coq : ¬ q ∣ d/(p*q)) :
    ∃ ps : List Nat, ps.Nodup ∧ ps.length = 3 ∧
      ∀ r ∈ ps, IsPrime r ∧ r % 4 = 3 ∧ r ∣ d := by
  let rem := d/(p*q)
  obtain ⟨r, pr, hr3, rd⟩ := prime_dvd_of_three_mod_four rem mod4
  have rp : p ≠ r := fun he => cop (show p ∣ rem by rw [he]; exact rd)
  have rq : q ≠ r := fun he => coq (show q ∣ rem by rw [he]; exact rd)
  have remD : rem ∣ d := ⟨p*q, split.trans (Nat.mul_comm _ _)⟩
  have pqD : p*q ∣ d := ⟨rem, split⟩
  refine ⟨[p,q,r], by simp [List.nodup_cons, hne, rp, rq], rfl, ?_⟩
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨hp, hp3, Nat.dvd_trans (Nat.dvd_mul_right _ _) pqD⟩
  · exact ⟨hq, hq3, Nat.dvd_trans (Nat.dvd_mul_left _ _) pqD⟩
  · exact ⟨pr, hr3, Nat.dvd_trans rd remD⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem three_factors_level_four :
    ∃ ps : List Nat, ps.Nodup ∧ ps.length = 3 ∧
      ∀ p ∈ ps, IsPrime p ∧ p % 4 = 3 ∧ p ∣ cofactor (base 4) := by
  apply three_from_residual _ 1459 139483
  · exact prime_of_trial _ 38 (by decide) (by decide) (by decide)
  · exact prime_of_trial _ 373 (by decide) (by decide) (by decide)
  all_goals decide

set_option exponentiation.threshold 1024 in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem three_factors_level_six :
    ∃ ps : List Nat, ps.Nodup ∧ ps.length = 3 ∧
      ∀ p ∈ ps, IsPrime p ∧ p % 4 = 3 ∧ p ∣ cofactor (base 6) := by
  apply three_from_residual _ 5419387 6049243
  · exact prime_of_trial _ 2328 (by decide) (by decide) (by decide)
  · exact prime_of_trial _ 2460 (by decide) (by decide) (by decide)
  all_goals decide

end DyadicLayers

/-! ## The classical bound and its strengthening -/

namespace DyadicLayers

private def HasCount (n count : Nat) : Prop :=
  ∃ ps : List Nat, ps.Nodup ∧ ps.length = count ∧
    ∀ p ∈ ps, IsPrime p ∧ p % 4 = 3 ∧ p ∣ n

private theorem combineCounts {s d t u : Nat}
    (old : HasCount s t) (new : HasCount d u) (coprime : Nat.gcd d s = 1) :
    HasCount (s*3*d) (t+u) := by
  obtain ⟨xs, hx, lx, px⟩ := old
  obtain ⟨ys, hy, ly, py⟩ := new
  refine ⟨xs ++ ys, List.nodup_append.mpr ⟨hx, hy, ?_⟩, by simp [lx, ly], ?_⟩
  · intro p hp q hq eq
    subst q
    have h := Nat.dvd_gcd (py p hq).2.2 (px p hp).2.2
    rw [coprime] at h
    have := Nat.eq_one_of_dvd_one h
    have := (px p hp).1.1
    omega
  · intro p hp
    rcases List.mem_append.mp hp with h | h
    · obtain ⟨prime, mod4, hd⟩ := px p h
      exact ⟨prime, mod4, Nat.dvd_trans (Nat.dvd_trans hd (Nat.dvd_mul_right _ _)) (Nat.dvd_mul_right _ _)⟩
    · obtain ⟨prime, mod4, hd⟩ := py p h
      exact ⟨prime, mod4, Nat.dvd_trans hd (Nat.dvd_mul_left _ _)⟩

private theorem grow {j t : Nat} (hj : 1 ≤ j) (old : HasCount (base j+1) t) :
    HasCount (base (j+1)+1) (t+1) := by
  obtain ⟨d, mod4, eqn, coprime⟩ := layer j hj
  obtain ⟨q, prime, residue, hd⟩ := prime_dvd_of_three_mod_four d mod4
  change HasCount (2^(3^(j+1))+1) (t+1)
  rw [eqn]
  apply combineCounts old _ coprime
  refine ⟨[q], by simp, rfl, ?_⟩
  intro p hp
  have : p = q := by simpa using hp
  simpa [this] using (show IsPrime q ∧ q % 4 = 3 ∧ q ∣ d from ⟨prime, residue, hd⟩)

private theorem jump {j t : Nat} (old : HasCount (base (j+1)+1) t)
    (extra : HasCount (cofactor (base (j+1))) 3) :
    HasCount (base (j+2)+1) (t+3) := by
  obtain ⟨_, eqn, coprime⟩ := dyadic_layer j
  rw [eqn]
  exact combineCounts old extra coprime

private theorem hasExtraFour (t : Nat) : HasCount (base (t+7)+1) (t+11) := by
  induction t with
  | zero =>
    have four : HasCount (base 4+1) 4 := seed_prime_count 3
    have five : HasCount (base 5+1) 7 := jump (j:=3) four three_factors_level_four
    have six : HasCount (base 6+1) 8 := grow (by decide) five
    exact jump (j:=5) six three_factors_level_six
  | succ t ih =>
    exact grow (by omega : 1 ≤ t+7) ih

private theorem refineResidue {p a : Nat} (hp : IsPrime p) (h4 : p % 4 = 3)
    (hd : p ∣ 2^a+1) : p % 8 = 3 := by
  have h7 : p % 8 ≠ 7 := fun h => seven_excluded hp h a hd
  omega

/-- Andreescu and Andrica, Problem 9.1.5: at least k distinct prime divisors of
    2^(3^k)+1 are congruent to 3 modulo 8. -/
theorem classical_bound (k : Nat) :
    ∃ ps : List Nat, ps.Nodup ∧ ps.length = k ∧
      ∀ p ∈ ps, IsPrime p ∧ p % 8 = 3 ∧ p ∣ 2^(3^k)+1 := by
  cases k with
  | zero => exact ⟨[], by simp, rfl, by simp⟩
  | succ k =>
    obtain ⟨ps, nodup, len, all⟩ := seed_prime_count k
    refine ⟨ps, nodup, len, ?_⟩
    intro p hp
    obtain ⟨prime, mod4, dvd⟩ := all p hp
    exact ⟨prime, refineResidue prime mod4 dvd, dvd⟩

/-- Two explicitly certified layers contribute four further distinct primes. -/
theorem strengthened_bound (k : Nat) (hk : 7 ≤ k) :
    ∃ ps : List Nat, ps.Nodup ∧ ps.length = k+4 ∧
      ∀ p ∈ ps, IsPrime p ∧ p % 8 = 3 ∧ p ∣ 2^(3^k)+1 := by
  let t := k-7
  have eqn : k = t+7 := by dsimp [t]; omega
  obtain ⟨ps, nodup, len, all⟩ := hasExtraFour t
  refine ⟨ps, nodup, by omega, ?_⟩
  intro p hp
  obtain ⟨prime, mod4, dvd⟩ := all p hp
  change p ∣ 2^(3^(t+7))+1 at dvd
  rw [← eqn] at dvd
  exact ⟨prime, refineResidue prime mod4 dvd, dvd⟩

/-- The strengthened count transfers to every n divisible by a binary seed
    whose exponent is an odd multiple of 3^k. -/
theorem strengthened_bound_of_seed_dvd {k t a n : Nat} (hk : 7 ≤ k)
    (exp : a = 3^k * (2*t+1)) (seed : 2^a+1 ∣ n) :
    ∃ ps : List Nat, ps.Nodup ∧ ps.length = k+4 ∧
      ∀ p ∈ ps, IsPrime p ∧ p % 8 = 3 ∧ p ∣ n := by
  have small : 2^(3^k)+1 ∣ 2^a+1 := by
    rw [exp, Nat.pow_mul]
    exact dvd_odd_power_add_one _ t (Nat.pow_pos (by decide))
  obtain ⟨ps, distinct, len, all⟩ := strengthened_bound k hk
  refine ⟨ps, distinct, len, ?_⟩
  intro p hp
  obtain ⟨pr, hr, hd⟩ := all p hp
  exact ⟨pr, hr, Nat.dvd_trans hd (Nat.dvd_trans small seed)⟩

end DyadicLayers

#print axioms DyadicLayers.classical_bound
#print axioms DyadicLayers.strengthened_bound
#print axioms DyadicLayers.strengthened_bound_of_seed_dvd
