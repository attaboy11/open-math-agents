import Std

namespace CyclotomicCofactor

/-- At an odd exponent, the quotient evaluated at `x` is congruent to the
exponent modulo `x+1`.  The natural multiplier is nonnegative for `2 ≤ x`. -/
theorem odd_quotient_expansion (x k : Nat) (hx : 2 ≤ x) :
    ∃ w : Nat, x ^ (2*k+1) + 1 = (x+1) * ((2*k+1) + (x+1)*w) := by
  let s := x - 2
  have xs : x = s + 2 := by dsimp [s]; omega
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨x^2*w + (s+1)*(2*k) + s, ?_⟩
    rw [show 2*(k+1)+1 = (2*k+1)+2 by omega, Nat.pow_add]
    have E := congrArg (· * x^2) hw
    rw [xs] at E ⊢
    grind only

/-- The equality of gcds also holds when the odd exponent is composite. -/
theorem odd_quotient_gcd (x k : Nat) (hx : 2 ≤ x) :
    Nat.gcd ((x^(2*k+1)+1)/(x+1)) (x+1) = Nat.gcd (2*k+1) (x+1) := by
  obtain ⟨w,hw⟩ := odd_quotient_expansion x k hx
  rw [hw, Nat.mul_div_right _ (Nat.zero_lt_succ _)]
  simp

/-- For a prime odd exponent `l` larger than `x+1`, the quotient has no
prime factor in common with `x+1`. Primality is written in divisor form. -/
theorem prime_quotient_gcd {x l : Nat} (hx : 2 ≤ x) (hl : x+1 < l)
    (hodd : l % 2 = 1) (hp : ∀ d : Nat, d ∣ l → d = 1 ∨ d = l) :
    Nat.gcd ((x^l+1)/(x+1)) (x+1) = 1 := by
  have hform : l = 2*(l/2)+1 := by omega
  rw [hform, odd_quotient_gcd x (l/2) hx, ← hform]
  rcases hp _ (Nat.gcd_dvd_left l (x+1)) with h | h
  · exact h
  · have hd := Nat.gcd_dvd_right l (x+1)
    rw [h] at hd
    have := Nat.le_of_dvd (Nat.zero_lt_succ x) hd
    omega

end CyclotomicCofactor

namespace CyclotomicCofactor

private theorem pow_of_period {z q h : Nat} (hq : 1 < q) (hr : z^h % q = 1) (m : Nat) :
    z^(h*m) % q = 1 := by
  rw [Nat.pow_mul, Nat.pow_mod, hr, Nat.one_pow, Nat.mod_eq_of_lt hq]

private theorem least_witness (P : Nat → Prop) (a : Nat) (ha : P a) :
    ∃ h : Nat, P h ∧ ∀ k : Nat, P k → h ≤ k := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    by_cases minimal : ∀ k, P k → a ≤ k
    · exact ⟨a, ha, minimal⟩
    · have smaller : ∃ k, P k ∧ k < a := by grind
      obtain ⟨k, hk, hka⟩ := smaller
      exact ih k hka hk

/-- Any positive return to one produces a least positive return whose
multiples are exactly all the returns. No primeness assumption is needed. -/
private theorem period_exists {z q n : Nat} (hq : 1 < q) (hn : 0 < n) (hret : z^n % q = 1) :
    ∃ h : Nat, 0 < h ∧ ∀ e, z^e % q = 1 ↔ h ∣ e := by
  obtain ⟨h,⟨hh,h1⟩,hmin⟩ := least_witness (fun e => 0 < e ∧ z^e % q = 1) n ⟨hn,hret⟩
  refine ⟨h,hh,fun e => ⟨?_,?_⟩⟩
  · intro he
    have congr : z^e % q = z^(e%h) % q := by
      conv => lhs; rw [← Nat.mod_add_div e h, Nat.pow_add, Nat.mul_mod]
      rw [pow_of_period hq h1, Nat.mul_one, Nat.mod_mod]
    have er : e % h < h := Nat.mod_lt _ hh
    have rem : e % h = 0 := by
      apply Classical.byContradiction
      intro nz
      have := hmin (e%h) ⟨by omega,congr ▸ he⟩
      omega
    exact Nat.dvd_of_mod_eq_zero rem
  · intro hd
    obtain ⟨k,rfl⟩ := hd
    exact pow_of_period hq h1 k

/-- It suffices to rule out division of the proposed period by 2 and `l`,
the only prime factors of `2^(t+1)*l`. -/
private theorem period_of_two_tests {h l t : Nat}
    (lp : ∀ d, d ∣ l → d = 1 ∨ d = l)
    (hd : h ∣ 2^(t+1)*l) (hn2 : ¬ h ∣ 2^t*l) (hnl : ¬ h ∣ 2^(t+1)) :
    h = 2^(t+1)*l := by
  obtain ⟨m,hm⟩ := hd
  have odd : m%2 = 1 := by
    apply Classical.byContradiction
    intro hn
    have even : 2 ∣ m := Nat.dvd_of_mod_eq_zero (by omega)
    obtain ⟨b,hb⟩ := even
    apply hn2
    refine ⟨b,?_⟩
    rw [hb,Nat.pow_succ] at hm
    have hx : 2 * (2^t*l) = 2*(h*b) := by grind only
    omega
  have co : Nat.Coprime m 2 := by
    show Nat.gcd m 2 = 1
    rw [Nat.gcd_comm, Nat.gcd_rec,odd]
    decide
  have dm : m ∣ 2^(t+1)*l := ⟨h,hm.trans (Nat.mul_comm _ _)⟩
  have ml : m ∣ l := (co.pow_right _).dvd_of_dvd_mul_left dm
  rcases lp m ml with one | eq
  · simpa [one] using hm.symm
  · apply False.elim (hnl ?_)
    rw [eq] at hm
    have lpos : 0 < l := by omega
    have : 2^(t+1) = h := Nat.eq_of_mul_eq_mul_right lpos hm
    rw [this]
    exact Nat.dvd_refl h

private theorem square_return {y q : Nat} (hq : 1 < q) (hy : 0 < y) (hyq : q ∣ y+1) :
    y^2 % q = 1 := by
  obtain ⟨k,hk⟩ := hyq
  obtain ⟨u,eu⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hy)
  have eqn : y^2 = 1+q*(k*u) := by
    rw [eu] at hk ⊢
    calc
      (u+1)^2 = 1+((u+1)+1)*u := by grind only
      _ = _ := by rw [hk,Nat.mul_assoc]
  rw [eqn, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hq]

/-- Every divisor greater than two of the odd-prime cyclotomic cofactor of
`2^(2^t)` has exact period `2^(t+1)*l` for the base two.  The statement
specifies all exponents giving residue one and even allows composite `q`. -/
theorem cofactor_order {q l t : Nat} (hq : 2 < q) (hl : 2^(2^t)+1 < l)
    (hodd : l % 2 = 1) (lp : ∀ d : Nat, d ∣ l → d = 1 ∨ d = l)
    (qd : q ∣ ((2^(2^t))^l+1)/(2^(2^t)+1)) :
    ∀ e : Nat, 2^e % q = 1 ↔ 2^(t+1)*l ∣ e := by
  let x : Nat := 2^(2^t)
  have hx : 2 ≤ x := by
    have hp : 1 ≤ 2^t := Nat.pow_pos (by decide)
    exact Nat.pow_le_pow_right (n := 2) (by decide) hp
  have hform : l = 2*(l/2)+1 := by omega
  have cop := prime_quotient_gcd (x := x) hx hl hodd lp
  have qsmall : ¬ q ∣ x+1 := by
    intro hd
    have u := Nat.dvd_gcd qd hd
    rw [cop] at u
    have := Nat.eq_one_of_dvd_one u
    omega
  have qbig : q ∣ x^l+1 := by
    obtain ⟨w,hw⟩ := odd_quotient_expansion x (l/2) hx
    rw [← hform] at hw
    change q ∣ (x^l+1)/(x+1) at qd
    rw [hw, Nat.mul_div_right _ (Nat.zero_lt_succ _)] at qd
    rw [hw]
    exact Nat.dvd_trans qd (Nat.dvd_mul_left _ _)
  have posL : 0 < l := by omega
  have hh : 1 < q := by omega
  have full : 2^(2^(t+1)*l) % q = 1 := by
    rw [show 2^(t+1)*l = (2^t*l)*2 by rw [Nat.pow_succ]; grind only,
      Nat.pow_mul, Nat.pow_mul]
    exact square_return hh (Nat.pow_pos (by omega : 0 < x)) qbig
  have half : 2^(2^t*l) % q ≠ 1 := by
    rw [Nat.pow_mul]
    intro h
    have z := Nat.mod_eq_zero_of_dvd qbig
    change x^l % q = 1 at h
    rw [Nat.add_mod, h, Nat.mod_eq_of_lt hh, Nat.mod_eq_of_lt hq] at z
    omega
  have small : 2^(2^(t+1)) % q ≠ 1 := by
    rw [Nat.pow_succ 2 t, Nat.pow_mul]
    intro h
    change x^2 % q = 1 at h
    have red : x^l % q = x%q := by
      conv => lhs; rw [hform, Nat.pow_succ,Nat.mul_mod,pow_of_period hh h]
      simp
    have z := Nat.mod_eq_zero_of_dvd qbig
    apply qsmall
    apply Nat.dvd_of_mod_eq_zero
    rwa [Nat.add_mod,red,← Nat.add_mod] at z
  obtain ⟨h,_,ret⟩ := period_exists hh (Nat.mul_pos (Nat.pow_pos (by decide)) posL) full
  have eqn := period_of_two_tests lp ((ret _).mp full)
    (fun hd => half ((ret _).mpr hd)) (fun hd => small ((ret _).mpr hd))
  simpa [eqn] using ret

end CyclotomicCofactor

namespace CyclotomicCofactor

private theorem doubling_perm {q : Nat} (qodd : q%2=1) :
    ((List.range' 1 (q-1)).map (fun a => (2*a)%q)).Perm (List.range' 1 (q-1)) := by
  let B := List.range' 1 (q-1)
  have mem (a : Nat) : a ∈ B ↔ 0 < a ∧ a < q := by
    change a ∈ List.range' 1 (q-1) ↔ _
    rw [List.mem_range'_1]
    omega
  have form (a : Nat) (ha : a < q) :
      (2*a)%q = if 2*a < q then 2*a else 2*a-q := by
    split
    · exact Nat.mod_eq_of_lt ‹_›
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  have nd : B.Nodup := List.nodup_range'
  have mapped : (B.map (fun a => (2*a)%q)).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem (p := nd)
    intro a b ha hb hab e
    have ⟨_,aq⟩ := (mem a).mp ha
    have ⟨_,bq⟩ := (mem b).mp hb
    change (2*a)%q = (2*b)%q at e
    rw [form a aq,form b bq] at e
    split at e <;> split at e <;> omega
  apply (List.perm_ext_iff_of_nodup mapped nd).mpr
  intro a
  rw [List.mem_map, mem]
  constructor
  · intro h
    obtain ⟨b,hb,rfl⟩ := h
    obtain ⟨bp,bq⟩ := (mem b).mp hb
    rw [form b bq]
    split <;> omega
  · intro ⟨ap,aq⟩
    by_cases even : a%2=0
    · refine ⟨a/2,(mem _).mpr ⟨by omega,by omega⟩,?_⟩
      rw [form _ (by omega), if_pos (by omega)]
      omega
    · refine ⟨(a+q)/2,(mem _).mpr ⟨by omega,by omega⟩,?_⟩
      rw [form _ (by omega), if_neg (by omega)]
      omega

private theorem product_doubling (xs : List Nat) (q : Nat) :
    (xs.map (fun a => (2*a)%q)).prod % q = (2^xs.length * xs.prod) % q := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons,List.prod_cons,List.length_cons,Nat.pow_succ]
    rw [Nat.mul_mod, Nat.mod_mod, ih, ← Nat.mul_mod]
    congr 1
    grind only

private theorem factorial_coprime {q : Nat} (qp : ∀d, d ∣ q → d=1 ∨ d=q)
    (xs : List Nat) (bounds : ∀ a ∈ xs, 0 < a ∧ a < q) : q.Coprime xs.prod := by
  induction xs with
  | nil => exact Nat.coprime_one_right _
  | cons a xs ih =>
    have ⟨apos,aq⟩ := bounds a (by simp)
    have co : q.Coprime a := by
      rcases qp _ (Nat.gcd_dvd_left q a) with one | eq
      · exact one
      · have hd := Nat.gcd_dvd_right q a
        rw [eq] at hd
        have := Nat.le_of_dvd apos hd
        omega
    exact co.mul_right (ih (fun b hb => bounds b (by simp [hb])))

/-- Fermat's little theorem for the base two and every prime q > 2. -/
theorem fermat_two {q : Nat} (hq : 2 < q) (qp : ∀d, d ∣ q → d=1 ∨ d=q) :
    2^(q-1)%q = 1 := by
  have odd : q%2=1 := by
    by_cases z : q%2=0
    · rcases qp 2 (Nat.dvd_of_mod_eq_zero z) with u | u <;> omega
    · omega
  let B := List.range' 1 (q-1)
  have pi := (doubling_perm odd).prod_nat
  have e := product_doubling B q
  change (B.map (fun a => (2*a)%q)).prod = B.prod at pi
  rw [pi] at e
  have len : B.length = q-1 := List.length_range'
  rw [len] at e
  have co : q.Coprime B.prod := factorial_coprime qp B (by
    intro a ha
    obtain ⟨u,v⟩ := List.mem_range'_1.mp ha
    omega)
  let x := 2^(q-1)
  have pos : 0 < x := Nat.pow_pos (by decide)
  change B.prod%q = (x*B.prod)%q at e
  obtain ⟨u,v,eq⟩ := Nat.mod_eq_mod_iff.mp e.symm
  have hd : q ∣ (x-1)*B.prod := by
    rw [Nat.sub_mul,Nat.one_mul,show x*B.prod-B.prod=v*q-u*q by omega]
    exact Nat.dvd_sub (Nat.dvd_mul_left _ _) (Nat.dvd_mul_left _ _)
  obtain ⟨k,hk⟩ := co.dvd_of_dvd_mul_right hd
  change x%q=1
  rw [show x = 1+q*k by omega, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

end CyclotomicCofactor

namespace PrimitiveCofactor

private theorem member_dvd_prod {q : Nat} {xs : List Nat} (hq : q ∈ xs) : q ∣ xs.prod := by
  induction xs with
  | nil => simp at hq
  | cons x xs ih =>
    rcases List.mem_cons.mp hq with rfl | htail
    · exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (ih htail) (Nat.dvd_mul_left _ _)

private theorem repeated_factor {xs : List Nat} (h : ¬xs.Nodup) :
    ∃ q ∈ xs, q * q ∣ xs.prod := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    by_cases hx : x ∈ xs
    · exact ⟨x, .head _, Nat.mul_dvd_mul_left x (member_dvd_prod hx)⟩
    · obtain ⟨q, hq, hd⟩ := ih (fun ht => h (List.nodup_cons.mpr ⟨hx, ht⟩))
      exact ⟨q, .tail _ hq, Nat.dvd_trans hd (Nat.dvd_mul_left _ _)⟩

private theorem prod_le_pow {xs : List Nat} {M : Nat} (h : ∀ q ∈ xs, q ≤ M) :
    xs.prod ≤ M ^ xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.prod_cons, List.length_cons, Nat.pow_succ, Nat.mul_comm _ M]
    exact Nat.mul_le_mul (h x (.head _)) (ih fun q hq => h q (.tail _ hq))

/-- A square divisor of the *cyclotomic cofactor* gives the Wieferich congruence
once the primitive order divides `q - 1`. A square divisor of a separate ambient
integer would not suffice. -/
theorem wieferich_of_square {q A C F : Nat} (hq : 1 < q) (h : q * q ∣ C)
    (hC : F * C = 2 ^ A + 1) (ho : A * 2 ∣ q - 1) :
    2 ^ (q - 1) % (q * q) = 1 := by
  obtain ⟨k, hk⟩ := Nat.dvd_trans h (Nat.dvd_mul_left C F)
  have eqn : 2 ^ A + 1 = (q * q) * k := hC.symm.trans hk
  have sqgt : 1 < q*q := by have := Nat.mul_le_mul hq hq; omega
  have hpos : 0 < 2 ^ A := Nat.pow_pos (by decide)
  obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : 2 ^ A ≠ 0)
  have m : (2 ^ A)^2 % (q*q) = 1 := by
    have e : (2 ^ A)^2 = 1 + (s*k)*(q*q) := by
      calc
        (2 ^ A)^2 = 1 + s*(2 ^ A+1) := by rw [hs]; grind
        _ = 1 + (s*k)*(q*q) := by rw [eqn]; grind
    rw [e, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt sqgt]
  obtain ⟨b,hb⟩ := ho
  rw [hb, Nat.pow_mul, Nat.pow_mul, Nat.pow_mod, m, Nat.one_pow, Nat.mod_eq_of_lt sqgt]

/-- For `x ≥ 2`, the cofactor of `x^l + 1` by `x + 1` is at least `x^(l-2)`. -/
theorem cofactor_lower {x l C : Nat} (hx : 2 ≤ x) (hl : 2 ≤ l)
    (hc : (x+1)*C = x^l+1) : x^(l-2) ≤ C := by
  obtain ⟨y,hy⟩ := Nat.exists_eq_add_of_le hx
  have e : x+1 ≤ x^2 := by rw [hy]; grind
  apply Nat.le_of_mul_le_mul_left (c := x+1) _ (by omega)
  calc
    (x+1)*x^(l-2) ≤ x^2 * x^(l-2) := Nat.mul_le_mul_right _ e
    _ = x^l := by rw [← Nat.pow_add]; congr 1; omega
    _ ≤ (x+1)*C := by omega

/-- Given a factorization of the cofactor into the specified primitive primes,
either one square divides the cofactor and its prime satisfies the base-2
Wieferich congruence, or the largest allowed prime bound has the given power
lower bound. `support` may omit other repeated prime divisors of the ambient
unitary perfect number. -/
theorem primitive_dichotomy {x l A C K : Nat} {xs support : List Nat}
    (hx : 2 ≤ x) (hl : 2 ≤ l) (hpow : x^l = 2^A) (hC : (x+1)*C = x^l+1)
    (hfac : xs.prod = C) (subset : xs ⊆ support) (hsize : support.length ≤ K)
    (horder : ∀ q ∈ xs, 1 < q ∧ A*2 ∣ q-1) :
    (∃ q ∈ xs, q*q ∣ C ∧ 2^(q-1) % (q*q) = 1) ∨
      (xs.Nodup ∧ ∀ M : Nat, 0 < M → (∀ q ∈ xs, q ≤ M) → x^(l-2) ≤ M^K) := by
  by_cases hd : xs.Nodup
  · refine Or.inr ⟨hd, ?_⟩
    intro M hM bound
    have hlen := Nat.le_trans (hd.length_le_of_subset subset) hsize
    calc
      x^(l-2) ≤ C := cofactor_lower hx hl hC
      _ = xs.prod := hfac.symm
      _ ≤ M^xs.length := prod_le_pow bound
      _ ≤ M^K := Nat.pow_le_pow_right hM hlen
  · obtain ⟨q,hq,hs⟩ := repeated_factor hd
    have hs' : q*q ∣ C := hfac ▸ hs
    exact Or.inl ⟨q,hq,hs',wieferich_of_square (horder q hq).1 hs' (hpow ▸ hC) (horder q hq).2⟩

/-- Divisor characterization of primality. -/
def IsPrime (q : Nat) : Prop := 2 ≤ q ∧ ∀ d, d ∣ q → d = 1 ∨ d = q

private theorem factorization (n : Nat) (hn : 0 < n) :
    ∃ xs : List Nat, xs.prod = n ∧ ∀ q ∈ xs, IsPrime q := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    classical
    by_cases h1 : n = 1
    · exact ⟨[], by simp [h1], by simp⟩
    by_cases hp : IsPrime n
    · exact ⟨[n], by simp, by simpa⟩
    obtain ⟨d,hd,hd1,hdn⟩ : ∃ d, d ∣ n ∧ d ≠ 1 ∧ d ≠ n := by
      apply Classical.byContradiction
      intro h
      apply hp
      refine ⟨by omega, fun d hd => ?_⟩
      by_cases h1 : d=1
      · exact Or.inl h1
      · exact Or.inr (Classical.byContradiction fun hn => h ⟨d,hd,h1,hn⟩)
    obtain ⟨k,hk⟩ := hd
    have dpos : 0 < d := by cases d <;> simp_all
    have kpos : 0 < k := by cases k <;> simp_all
    have dl : d < n := by have := Nat.le_of_dvd hn (show d ∣ n from ⟨k,hk⟩); omega
    have kl : k < n := by
      rw [hk]
      simpa using Nat.mul_lt_mul_of_pos_right (by omega : 1 < d) kpos
    obtain ⟨xs,ex,hx⟩ := ih d dl dpos
    obtain ⟨ys,ey,hy⟩ := ih k kl kpos
    exact ⟨xs++ys, by simp [ex,ey,hk], fun q hm => (List.mem_append.mp hm).elim (hx q) (hy q)⟩

/-- A prime factor witnessing the alternative, without an input factorization. -/
theorem prime_witness {x l A C K : Nat} {support : List Nat}
    (hx : 2 ≤ x) (hl : 3 ≤ l) (hpow : x^l = 2^A) (hC : (x+1)*C = x^l+1)
    (hsize : support.length ≤ K)
    (hprim : ∀ q, IsPrime q → q ∣ C → q ∈ support ∧ A*2 ∣ q-1) :
    ∃ q ∈ support, IsPrime q ∧ q ∣ C ∧
      ((q*q ∣ C ∧ 2^(q-1) % (q*q) = 1) ∨ x^(l-2) ≤ q^K) := by
  have lower := cofactor_lower hx (by omega) hC
  have cx : x ≤ x^(l-2) := Nat.le_self_pow (by omega) x
  obtain ⟨xs,hfac,hpr⟩ := factorization C (by omega)
  have d (q : Nat) (hq : q ∈ xs) : q ∣ C := hfac ▸ member_dvd_prod hq
  have mem (q : Nat) (hq : q ∈ xs) := hprim q (hpr q hq) (d q hq)
  have sub : xs ⊆ support := fun {q} hq => (mem q hq).1
  obtain hs | ⟨_,hs⟩ := primitive_dichotomy hx (by omega) hpow hC hfac sub hsize
    (fun q hq => ⟨(hpr q hq).1,(mem q hq).2⟩)
  · obtain ⟨q,hq,hq2,w⟩ := hs
    exact ⟨q,(mem q hq).1,hpr q hq,d q hq,Or.inl ⟨hq2,w⟩⟩
  · have nonempty : xs ≠ [] := by intro e; simp [e] at hfac; omega
    let q := xs.max nonempty
    have hq : q ∈ xs := List.max_mem nonempty
    exact ⟨q,(mem q hq).1,hpr q hq,d q hq,Or.inr (hs q (by have := (hpr q hq).1; omega)
      (fun _ hm => List.le_max_of_mem hm))⟩

#print axioms prime_witness
end PrimitiveCofactor

namespace PrimitiveCofactor

/-- Exact quotient of the first odd-prime layer after the Fermat number. -/
def layer (t l : Nat) : Nat := ((2^(2^t))^l+1)/(2^(2^t)+1)

/-- Specialization removing two distinct members from a list of at most 20.
The hypothesis `covered` is the branch hypothesis on primes of the binary seed
with the indicated exact return period. -/
theorem binary_layer {t l j r z : Nat} {S : List Nat}
    (hl : 2^(2^t)+1 < l) (hp : IsPrime l)
    (hS : S.length ≤ 20) (hrS : r ∈ S) (hzS : z ∈ S)
    (hr : ¬r ∣ 2^((2^t*l)*(2*j+1))+1) (hz : z ∣ 2^(2^t)+1)
    (covered : ∀ q, IsPrime q → 2 < q → q ∣ 2^((2^t*l)*(2*j+1))+1 →
      (∀ e, 2^e%q=1 ↔ 2^(t+1)*l ∣ e) → q ∈ S) :
    ∃ q ∈ S, IsPrime q ∧ q ∣ layer t l ∧ q ≠ r ∧ q ≠ z ∧
      ((q*q ∣ layer t l ∧ 2^(q-1) % (q*q) = 1) ∨ (2^(2^t))^(l-2) ≤ q^18) := by
  let x := 2^(2^t)
  let C := layer t l
  have hcdef : C = (x^l+1)/(x+1) := rfl
  have hx : 2 ≤ x := Nat.le_self_pow (Nat.ne_of_gt (Nat.pow_pos (by decide))) 2
  have hl' : x+1 < l := hl
  have ho : l%2 = 1 := by
    by_cases he : l%2 = 0
    · rcases hp.2 2 (Nat.dvd_of_mod_eq_zero he) with eq | eq <;> omega
    · omega
  have form : l = 2*(l/2)+1 := by omega
  have eqn : (x+1)*C = x^l+1 := by
    rw [hcdef, form]
    obtain ⟨w,hw⟩ := CyclotomicCofactor.odd_quotient_expansion x (l/2) hx
    rw [hw, Nat.mul_div_right _ (by omega)]
  have cg : Nat.gcd C (x+1) = 1 := CyclotomicCofactor.prime_quotient_gcd hx hl' ho hp.2
  have xc : x^l = 2^(2^t*l) := (Nat.pow_mul 2 (2^t) l).symm
  have dseed : x^l+1 ∣ 2^((2^t*l)*(2*j+1))+1 := by
    rw [Nat.pow_mul, ← xc]
    obtain ⟨w,hw⟩ := CyclotomicCofactor.odd_quotient_expansion (x^l) j
      (Nat.le_trans hx (Nat.le_self_pow (by omega) x))
    exact ⟨_,hw⟩
  have cseed := Nat.dvd_trans (eqn ▸ Nat.dvd_mul_left C (x+1)) dseed
  have hzr : z ≠ r := by
    rintro rfl
    exact hr (Nat.dvd_trans (Nat.dvd_trans hz (eqn ▸ Nat.dvd_mul_right (x+1) C)) dseed)
  have nzr (q : Nat) (hq : IsPrime q) (qd : q ∣ C) : q ≠ r ∧ q ≠ z := by
    constructor
    · rintro rfl; exact hr (Nat.dvd_trans qd cseed)
    · rintro rfl
      have d1 := Nat.dvd_gcd qd hz
      rw [cg] at d1
      have := Nat.eq_one_of_dvd_one d1
      have := hq.1
      omega
  let rest := (S.erase r).erase z
  have short : rest.length ≤ 18 := by
    have hz' : z ∈ S.erase r := (List.mem_erase_of_ne hzr).mpr hzS
    simp only [rest, List.length_erase_of_mem hz', List.length_erase_of_mem hrS]
    omega
  obtain ⟨q,hqS,hq,qd,out⟩ := prime_witness (A := 2^t*l) (C := C) (x := x) (l := l)
    hx (by omega) xc eqn short (by
      intro q hq qd
      have hqgt : 2 < q := by
        have htwo := hq.1
        by_cases eq : q = 2
        · subst q
          have ds := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans qd cseed)
          have pos : 0 < (2^t*l)*(2*j+1) :=
            Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)) (by omega)
          obtain ⟨b,hb⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
          rw [hb,Nat.pow_succ] at ds
          omega
        · omega
      have order := CyclotomicCofactor.cofactor_order hqgt hl ho hp.2 qd
      have ins := covered q hq hqgt (Nat.dvd_trans qd cseed) order
      have lg := (order (q-1)).mp (CyclotomicCofactor.fermat_two hqgt hq.2)
      have hlg : (2^t*l)*2 ∣ q-1 := by simpa only [Nat.pow_succ, Nat.mul_right_comm] using lg
      have hn := nzr q hq qd
      exact ⟨(List.mem_erase_of_ne hn.2).mpr ((List.mem_erase_of_ne hn.1).mpr ins),hlg⟩)
  exact ⟨q,List.mem_of_mem_erase (List.mem_of_mem_erase hqS),hq,qd,(nzr q hq qd).1,(nzr q hq qd).2,out⟩

#print axioms binary_layer
end PrimitiveCofactor
