import DivisorCost

/-!
## Antichain cuts in a prime forest

Work on the third step of AaronChapman's #219757. We use the Packet formalism
of DivisorCost, based on the prime forests of futurum-dev and others there.
At an antichain replace each selected prime q by −1, passing the modified
value to its parent. The residual product is simultaneously small in absolute
value and congruent to the original product to a prescribed modulus.
-/
namespace UnitaryCore.Cut
open Finset

def weight (p : ℕ) : ℕ := (p-1)/2

/-- A witness for a modification that is either trivial or strictly smaller. -/
def Shadow (x D c w : ℕ) : Prop :=
  ∃ y : ℤ, (D:ℤ) ∣ c*((x:ℤ)-y) ∧
    (w=1 ∧ y=x ∨ (|y|+1)*w ≤ (x:ℤ)-1)

lemma unmodified {x D c : ℕ} : Shadow x D c 1 := by
  exact ⟨x,by simp,Or.inl ⟨rfl,rfl⟩⟩

lemma negative {p D c : ℕ} (hp : 3 < p) (d : D ∣ c*(1+p)) :
    Shadow p D c (weight p) := by
  refine ⟨-1,?_,Or.inr ?_⟩
  · have h : (D:ℤ) ∣ c*((1:ℤ)+p) := by exact_mod_cast d
    convert h using 1
    ring
  · norm_num [weight]
    omega

lemma Shadow.combine {x z D c w v : ℕ} (h : Shadow x D c w) (g : Shadow z D c v)
    (hx : 0 < x) (hz : 0 < z) : Shadow (x*z) D c (w*v) := by
  rcases h with ⟨a,ha,ea⟩
  rcases g with ⟨b,hb,eb⟩
  refine ⟨a*b,?_,?_⟩
  · convert dvd_add (dvd_mul_of_dvd_right ha (z:ℤ)) (dvd_mul_of_dvd_right hb a) using 1
    · rfl
    · push_cast
      ring
  · rw [abs_mul]
    push_cast
    have ix : (1:ℤ) ≤ x := by omega
    have iz : (1:ℤ) ≤ z := by omega
    rcases ea with ⟨rfl,rfl⟩|ha'
    · rcases eb with ⟨rfl,rfl⟩|hb'
      · exact Or.inl ⟨by norm_num,rfl⟩
      · right
        rw [abs_of_nonneg (Int.natCast_nonneg _)]
        calc
          _ ≤ (x:ℤ)*((|b|+1)*v) := by
            norm_num
            nlinarith only [mul_le_mul_of_nonneg_right ix (Int.natCast_nonneg v)]
          _ ≤ (x:ℤ)*(z-1) := mul_le_mul_of_nonneg_left hb' (Int.natCast_nonneg _)
          _ ≤ (x:ℤ)*z - 1 := by linarith
    · right
      rcases eb with ⟨rfl,rfl⟩|hb'
      · rw [abs_of_nonneg (Int.natCast_nonneg _)]
        calc
          _ ≤ ((|a|+1)*w)*(z:ℤ) := by
            norm_num
            nlinarith only [mul_le_mul_of_nonneg_right iz (Int.natCast_nonneg w)]
          _ ≤ ((x:ℤ)-1)*z := mul_le_mul_of_nonneg_right ha' (Int.natCast_nonneg _)
          _ ≤ (x:ℤ)*z - 1 := by linarith
      · calc
          _ ≤ ((|a|+1)*w)*((|b|+1)*v) := by
            have e : |a| * |b|+1 ≤ (|a|+1)*(|b|+1) := by nlinarith [abs_nonneg a,abs_nonneg b]
            convert mul_le_mul_of_nonneg_right e (show (0:ℤ) ≤ (w:ℤ)*v by positivity) using 1
            · rfl
            · ring
          _ ≤ ((x:ℤ)-1)*(z-1) := mul_le_mul ha' hb' (by positivity) (by omega)
          _ ≤ (x:ℤ)*z - 1 := by linarith

lemma Shadow.lift {p l x D c w : ℕ} (s : Shadow x D (c*l) w)
    (mul : 1+p=l*x) (l2 : 2 ≤ l) : Shadow p D c w := by
  rcases s with ⟨a,ha,ea⟩
  have eq : (1:ℤ)+p=l*(x:ℤ) := by exact_mod_cast mul
  have large : (2:ℤ) ≤ l := by omega
  refine ⟨l*a-1,?_,?_⟩
  · convert ha using 1
    push_cast
    linear_combination (c:ℤ)*eq
  · rcases ea with ⟨rfl,rfl⟩|ha'
    · left
      exact ⟨rfl,by linarith⟩
    · right
      have e : |(l:ℤ)*a-1|+1 ≤ l*(|a|+1) := by
        have h := abs_sub ((l:ℤ)*a) 1
        rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg _),abs_one] at h
        linarith
      calc
        _ ≤ ((l:ℤ)*(|a|+1))*w := mul_le_mul_of_nonneg_right e (Int.natCast_nonneg _)
        _ = (l:ℤ)*((|a|+1)*w) := by ring
        _ ≤ (l:ℤ)*(x-1) := mul_le_mul_of_nonneg_left ha' (Int.natCast_nonneg _)
        _ ≤ (p:ℤ)-1 := by linarith

lemma above {x k j : ℕ} {S : Finset ℕ} {F : ℕ → Prop}
    (H : Packet x k j S) (ne : ∃ p ∈ S, F p)
    (up : ∀ p ∈ S, ∀ q ∈ S, p ∣ 1+q → F p → F q) :
    ∃ p ∈ S, F p ∧ p ∣ x := by
  classical
  obtain ⟨s,hs,fs⟩ := ne
  obtain ⟨p,pm,hmax⟩ := exists_max_image (S.filter F) id ⟨s,mem_filter.mpr ⟨hs,fs⟩⟩
  obtain ⟨hp,fp⟩ := mem_filter.mp pm
  refine ⟨p,hp,fp,?_⟩
  have pr := H.prime p hp
  have d : p ∣ x * (∏ q ∈ S, (1+q)) := by
    rw [H.eqn]
    exact dvd_mul_of_dvd_right (dvd_prod_of_mem (fun q : ℕ => q) hp) _
  rcases pr.dvd_mul.mp d with dx|dr
  · exact dx
  obtain ⟨q,hq,dq⟩ := (pr.prime.dvd_finsetProd_iff (fun q : ℕ => 1+q)).mp dr
  have le : q ≤ p := hmax q (mem_filter.mpr ⟨hq,up p hp q hq dq fp⟩)
  have l := H.big p hp
  have m := Nat.le_of_dvd (by omega : 0 < 1+q) dq
  have op := Nat.odd_iff.mp (pr.odd_of_ne_two (by omega))
  have oq := Nat.odd_iff.mp ((H.prime q hq).odd_of_ne_two (by have := H.big q hq;omega))
  have eq : p=q := by omega
  have d1 : p ∣ 1 := (Nat.dvd_add_left (dvd_of_eq eq)).mp dq
  have := Nat.le_of_dvd (by decide : 0 < 1) d1
  omega

lemma children {x k j p z l w : ℕ} {S : Finset ℕ} (H : Packet x k j S)
    (hp : p ∈ S) (mul : x=p*z) (el : 1+p=l*w)
    (avoid : ∀ q ∈ S, ¬ q ∣ l) :
    ∃ U V : Finset ℕ, U ⊆ S.erase p ∧ V ⊆ S.erase p ∧ Disjoint U V ∧
       U ∪ V = S.erase p ∧ ∃ i o a b, Packet w i o U ∧ Packet z a b V := by
  have sub := erase_subset p S
  have small : Packet ((1+p)*z) k j (S.erase p) := by
    refine ⟨fun q h => H.prime q (sub h),fun q h => H.big q (sub h),?_⟩
    have eq := H.eqn
    rw [mul,← Finset.mul_prod_erase S (fun n : ℕ => 1+n) hp,
      ← Finset.mul_prod_erase S (fun n : ℕ => n) hp] at eq
    apply Nat.eq_of_mul_eq_mul_left (H.prime _ hp).pos
    convert eq using 1 <;> ring
  obtain ⟨U,V,us,vs,uv,un,i,o,_,_,P,Q⟩ := small.split
  rw [el] at P
  obtain ⟨W,T,ws,_,_,wt,_,_,_,_,R,G⟩ := P.split
  have emp : W = ∅ := by
    by_contra no
    obtain ⟨q,hq⟩ := nonempty_of_ne_empty no
    obtain ⟨y,hy,_,d⟩ := above (F:=fun _ => True) R ⟨q,hq,trivial⟩ (by simp)
    exact avoid y (sub (us (ws hy))) d
  rw [emp,empty_union] at wt
  subst T
  exact ⟨U,V,us,vs,uv,un,_,_,_,_,G,Q⟩

/-- F contains the selected antichain L and all its ancestors.
A parent of a member of F is in F but cannot be selected.
The available multiplier is c on entry to the forest. At p the
divisor l p of p+1 can be passed to its children. A vertex q may
claim u q if its parent p can provide it as a divisor of u p * l p. -/
structure Certificate (x D c : ℕ) (S : Finset ℕ)
    (F L : ℕ → Prop) (l u : ℕ → ℕ) : Prop where
  marked : ∀ p ∈ S, L p → F p
  up : ∀ p ∈ S, ∀ q ∈ S, p ∣ 1+q → F p → F q ∧ ¬L q
  large : ∀ p ∈ S, 2 ≤ l p
  divides : ∀ p ∈ S, l p ∣ 1+p
  avoid : ∀ p ∈ S, ∀ q ∈ S, ¬ q ∣ l p
  top : ∀ p ∈ S, p ∣ x → u p ∣ c
  path : ∀ p ∈ S, ∀ q ∈ S, p ∣ 1+q → u p ∣ u q * l q
  cut : ∀ p ∈ S, L p → D ∣ u p * (1+p)

lemma Certificate.restrict {x y D c c' : ℕ} {S T : Finset ℕ}
    {F L : ℕ → Prop} {l u : ℕ → ℕ} (h : Certificate x D c S F L l u)
    (sub : T ⊆ S) (top : ∀ p ∈ T, p ∣ y → u p ∣ c') :
    Certificate y D c' T F L l u :=
  ⟨fun p hp => h.marked p (sub hp),
   fun p hp q hq => h.up p (sub hp) q (sub hq),
   fun p hp => h.large p (sub hp),
   fun p hp => h.divides p (sub hp),
   fun p hp q hq => h.avoid p (sub hp) q (sub hq),
   top,fun p hp q hq => h.path p (sub hp) q (sub hq),
   fun p hp => h.cut p (sub hp)⟩

theorem modify {x k j D c : ℕ} {S : Finset ℕ} {F L : ℕ → Prop}
    {l u : ℕ → ℕ} [DecidablePred L] (H : Packet x k j S)
    (h : Certificate x D c S F L l u) :
    Shadow x D c (∏ q ∈ S.filter L, weight q) := by
  classical
  induction S using Finset.strongInductionOn generalizing x k j c with
  | _ S ih =>
    by_cases has : ∃ q ∈ S, L q
    case neg =>
      have empty : S.filter L = ∅ := by
        ext p
        simp only [mem_filter,notMem_empty,iff_false]
        exact fun hq => has ⟨p,hq⟩
      rw [empty,prod_empty]
      exact unmodified
    obtain ⟨t,ht,lt⟩ := has
    obtain ⟨p,hp,_,dp⟩ := above (F:=F) H ⟨t,ht,h.marked t ht lt⟩
      (fun i hi q hq d f => (h.up i hi q hq d f).1)
    obtain ⟨z,hz⟩ := dp
    obtain ⟨w,hw⟩ := h.divides p hp
    obtain ⟨U,V,ue,ve,uv,un,i,o,a,b,A,B⟩ := children H hp hz hw (h.avoid p hp)
    have us := ue.trans (erase_subset p S)
    have vs := ve.trans (erase_subset p S)
    have uss := Finset.ssubset_of_subset_of_ssubset ue (erase_ssubset hp)
    have vss := Finset.ssubset_of_subset_of_ssubset ve (erase_ssubset hp)
    have uP := h.top p hp (by rw [hz]; exact dvd_mul_right p z)
    have right := ih _ vss B (h.restrict (c':=c) vs (fun q hq d =>
      h.top q (vs hq) (d.trans (by rw [hz]; exact dvd_mul_left z p))))
    have e : insert p U ∪ V = S := by rw [insert_union,un,insert_erase hp]
    have sep : Disjoint (insert p U) V := disjoint_insert_left.mpr
      ⟨fun hx => (mem_erase.mp (ve hx)).1 rfl,uv⟩
    have left : Shadow p D c (∏ q ∈ (insert p U).filter L, weight q) := by
      by_cases lp : L p
      · have empty : U.filter L = ∅ := by
          by_contra no
          obtain ⟨s,hs⟩ := nonempty_of_ne_empty no
          obtain ⟨sq,ls⟩ := mem_filter.mp hs
          obtain ⟨q,hq,fq,d⟩ := above (F:=F) A ⟨s,sq,h.marked s (us sq) ls⟩
            (fun i hi q hq d f => (h.up i (us hi) q (us hq) d f).1)
          exact (h.up q (us hq) p hp (d.trans (by rw [hw];exact dvd_mul_left w _)) fq).2 lp
        rw [filter_insert,if_pos lp,empty,insert_empty_eq,prod_singleton]
        exact negative (H.big p hp) ((h.cut p hp lp).trans (Nat.mul_dvd_mul uP (dvd_refl _)))
      · rw [filter_insert,if_neg lp]
        apply Shadow.lift _ hw (h.large p hp)
        apply ih _ uss A
        apply h.restrict us
        intro q hq dq
        exact (h.path q (us hq) p hp (dq.trans (by rw [hw];exact dvd_mul_left w _))).trans
          (Nat.mul_dvd_mul uP (dvd_refl _))
    have wz : 0 < z := B.positive
    rw [hz,← e,filter_union,prod_union (Disjoint.mono (filter_subset _ _) (filter_subset _ _) sep)]
    exact left.combine right (H.prime p hp).pos wz

lemma Shadow.bound {C D x n w : ℕ} (s : Shadow x D 1 w) (many : 1 < w)
    (mul : C*x=1+n) (div : D ∣ n) (large : 2 ≤ C) : D*w < n := by
  obtain ⟨y,dy,ey⟩ := s
  simp only [Nat.cast_one,one_mul] at dy
  rcases ey with e|bound
  · omega
  have c2 : (2:ℤ) ≤ C := by omega
  have eq : (C:ℤ)*x = 1+n := by exact_mod_cast mul
  have dd : (D:ℤ) ∣ (C:ℤ)*y-1 := by
    rw [show (C:ℤ)*y-1 = n - (C:ℤ)*(x-y) by linear_combination eq]
    exact dvd_sub (Nat.cast_dvd_cast div) (dvd_mul_of_dvd_right dy _)
  have ne : (C:ℤ)*y-1 ≠ 0 := by
    by_cases low : y≤0
    · have := mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg C) low
      omega
    have := mul_le_mul_of_nonneg_left (show (1:ℤ)≤y by omega) (Int.natCast_nonneg C)
    omega
  have le : (D:ℤ) ≤ |(C:ℤ)*y-1| := Int.le_of_dvd (abs_pos.mpr ne) (by
    cases le_total ((C:ℤ)*y-1) 0 with
    | inl h => rw [abs_of_nonpos h]; exact dvd_neg.mpr dd
    | inr h => rw [abs_of_nonneg h]; exact dd)
  have g := abs_sub ((C:ℤ)*y) 1
  rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg _),abs_one] at g
  have b : (D:ℤ) ≤ (C:ℤ)*(|y|+1) := by linarith
  have end' : (D:ℤ)*w < n := calc
    _ ≤ (C:ℤ)*(|y|+1)*w := mul_le_mul_of_nonneg_right b (Int.natCast_nonneg _)
    _ = (C:ℤ)*((|y|+1)*w) := by ring
    _ ≤ (C:ℤ)*(x-1) := mul_le_mul_of_nonneg_left bound (Int.natCast_nonneg _)
    _ < n := by linarith
  exact_mod_cast end'

/-- Arbitrary antichain bound for a nearly divisible source. -/
theorem antichain {x k j D C n : ℕ} {S : Finset ℕ} {F L : ℕ → Prop}
    {l u : ℕ → ℕ} [DecidablePred L] (H : Packet x k j S)
    (h : Certificate x D 1 S F L l u)
    (ne : ∃ q ∈ S, L q) (mul : C*x=1+n) (dc : D ∣ n) (lc : 2 ≤ C) :
    D*(∏ q ∈ S.filter L, weight q) < n := by
  apply (modify H h).bound _ mul dc lc
  obtain ⟨p,hp,lp⟩ := ne
  have f : ∀ q ∈ S.filter L, 1 < weight q := by
    intro q hq
    have qq := (mem_filter.mp hq).1
    have big := H.big q qq
    have odd := Nat.odd_iff.mp ((H.prime q qq).odd_of_ne_two (by omega))
    unfold weight
    omega
  have mem : p ∈ S.filter L := mem_filter.mpr ⟨hp,lp⟩
  exact (f p mem).trans_le (Nat.le_of_dvd (Finset.prod_pos
    (fun q hq => lt_trans Nat.zero_lt_one (f q hq))) (dvd_prod_of_mem weight mem))

#print axioms antichain
end UnitaryCore.Cut


namespace UnitaryCore.Cut
open Finset

lemma misses {x r p m : ℕ} (eq : 3*x=1+2^r) (odd : Odd r)
    (hp : 3 < p) (em : 1+p=2^m) (om : Odd m) : ¬ p ∣ x := by
  intro dx
  have d : p ∣ 1+2^r := by rw [←eq]; exact dvd_mul_of_dvd_right dx _
  have e := d.trans (nested_seed (odd.mul om) (dvd_mul_right r m))
  have mo : 1 ≡ 2^m [MOD p] := by
    rw [←em]
    exact (Nat.modEq_iff_dvd' (by omega)).mpr (by simp)
  have h : 1+1 ≡ 1+2^(r*m) [MOD p] := by
    simpa only [one_pow, ← pow_mul, Nat.mul_comm m r] using (mo.pow r).add_left 1
  have small := Nat.le_of_dvd (by decide : 0 < 1+1)
    (Nat.modEq_zero_iff_dvd.mp (h.trans (Nat.modEq_zero_iff_dvd.mpr e)))
  omega

/-- For any subset T of Mersenne tips of the binary packet, every
selected exponent m contributes a factor 2^(m−1)−1. An additional
power 2^(b+1) comes from the least selected exponent b, including
one extra factor because a Mersenne prime cannot be a binary root. -/
theorem marked_tips {x k j r b : ℕ} {S T : Finset ℕ} {m : ℕ → ℕ}
    (H : Packet x k j S) (eq : 3*x=1+2^r) (odd : Odd r)
    (ts : T ⊆ S) (ne : T.Nonempty)
    (tips : ∀ p ∈ T, Odd (m p) ∧ 1+p=2^(m p) ∧ b ≤ m p) :
    2^(b+1) * (∏ p ∈ T, weight p) < 2^r := by
  classical
  let u (p : ℕ) := if p ∈ T then 2 else 1
  have cert : Certificate x (2^(min (b+1) r)) 1 S (fun _ => True)
      (fun p => p ∈ T) (fun _ => 2) u := by
    constructor
    · simp
    · intro p hp q hq d _
      refine ⟨trivial,?_⟩
      intro qt
      rw [(tips q qt).2.1] at d
      have := Nat.le_of_dvd (by decide : 0 < 2) ((H.prime p hp).dvd_of_dvd_pow d)
      have := H.big p hp
      omega
    · simp
    · intro p hp
      have op := Nat.odd_iff.mp ((H.prime p hp).odd_of_ne_two (by have := H.big p hp; omega))
      omega
    · intro p hp q hq d
      have := Nat.le_of_dvd (by decide : 0 < 2) d
      have := H.big q hq
      omega
    · intro p hp dx
      have notin : p ∉ T := fun pt => misses eq odd (H.big p hp)
        (tips p pt).2.1 (tips p pt).1 dx
      simp [u,notin]
    · intro p hp q hq _
      by_cases pt : p ∈ T
      · rw [show u p=2 by simp [u,pt]]
        exact dvd_mul_left 2 (u q)
      · simp [u,pt]
    · intro p hp pt
      obtain ⟨_,em,bm⟩ := tips p pt
      rw [em,show u p = 2 by simp [u,pt],← pow_succ']
      exact Nat.pow_dvd_pow _ ((min_le_left _ _).trans (by omega))
  obtain ⟨p,hp⟩ := ne
  have e := antichain H cert ⟨p,ts hp,hp⟩ eq
    (Nat.pow_dvd_pow _ (min_le_right _ _)) (by decide)
  have f : S.filter (fun q => q ∈ T) = T := by
    ext q
    simp only [mem_filter]
    exact ⟨And.right,fun a => ⟨ts a,a⟩⟩
  rw [f] at e
  by_cases br : b+1 ≤ r
  · rwa [Nat.min_eq_left br] at e
  rw [Nat.min_eq_right (by omega)] at e
  have pos : 0 < ∏ p ∈ T, weight p := by
    refine prod_pos (fun q hq => ?_)
    have := H.big q (ts hq)
    unfold weight
    omega
  have le := Nat.mul_le_mul_left (2^r) (show 1 ≤ ∏ p ∈ T, weight p from pos)
  omega

#print axioms marked_tips

lemma weight_bound {T : Finset ℕ} {m : ℕ → ℕ}
    (tips : ∀ p ∈ T, 3 ≤ m p ∧ Odd (m p) ∧ 1+p=2^(m p)) :
    2^(∑ p ∈ T, (m p - 1)) ≤ 2 * (∏ p ∈ T, weight p) := by
  have lo (p) (hp : p ∈ T) : 8 ≤ 1+p := by
    rw [(tips p hp).2.2]
    exact Nat.pow_le_pow_right (by decide : 0<2) (tips p hp).1
  have gap (p) (hp : p ∈ T) (q) (hq : q ∈ T) (lt : p<q) : 4*(1+p) ≤ 1+q := by
    obtain ⟨_,op,ep⟩ := tips p hp
    obtain ⟨_,oq,eq⟩ := tips q hq
    have a : m p < m q := by
      by_contra! h
      have := Nat.pow_le_pow_right (by decide : 0<2) h
      omega
    have o := Nat.odd_iff.mp op
    have o' := Nat.odd_iff.mp oq
    rw [ep,eq,show 4*(2:ℕ)^(m p)=2^(m p+2) by ring]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have sm := quarter_tail T 8 (by decide) lo gap
  have prod := product_union (T:=T) (fun p => (2:ℚ)/(p+1)) (fun _ _ => by positivity)
    (fun p hp => by
      have q : (8:ℚ) ≤ 1+p := by exact_mod_cast lo p hp
      exact (div_le_iff₀ (by positivity)).mpr (by linarith))
  have direct : (1:ℚ)/2 ≤ ∏ p ∈ T, ((weight p:ℚ) / (2:ℚ)^(m p - 1)) := by
    have eq (p) (hp : p ∈ T) : 1 - (2:ℚ)/(p+1) = (weight p:ℚ) / (2:ℚ)^(m p - 1) := by
      obtain ⟨mp,_,ep⟩ := tips p hp
      have e : 1+p=2^(m p-1)*2 := by rw [←pow_succ,show m p -1 +1 = m p by omega]; exact ep
      have e' : weight p + 1 = 2^(m p-1) := by unfold weight; omega
      have b : (1:ℚ)+p=2^(m p-1)*2 := by exact_mod_cast e
      have c : (weight p:ℚ)+1=2^(m p-1) := by exact_mod_cast e'
      rw [add_comm (p:ℚ) 1,b]
      field_simp
      nlinarith only [c]
    rw [← Finset.prod_congr (rfl : T=T) eq]
    exact le_trans (by norm_num at sm;linarith) prod
  rw [Finset.prod_div_distrib,Finset.prod_pow_eq_pow_sum] at direct
  have cmp := (div_le_div_iff₀ (by norm_num) (by positivity)).mp direct
  rw [one_mul,mul_comm _ (2:ℚ)] at cmp
  exact_mod_cast cmp

/-- If b is the smallest exponent in the marked set, it is charged once
besides the sum of all exponent costs m−1. -/
theorem mersenne_sum {x k j r b : ℕ} {S T : Finset ℕ} {m : ℕ → ℕ}
    (H : Packet x k j S) (eq : 3*x=1+2^r) (odd : Odd r)
    (ts : T ⊆ S) (ne : T.Nonempty)
    (tips : ∀ p ∈ T, 3 ≤ m p ∧ Odd (m p) ∧ 1+p=2^(m p) ∧ b ≤ m p) :
    b + (∑ p ∈ T, (m p - 1)) < r := by
  have bound := marked_tips (m:=m) (b:=b) H eq odd ts ne (fun p hp => (tips p hp).2)
  have ww := weight_bound (T:=T) (m:=m) (fun p hp =>
    ⟨(tips p hp).1,(tips p hp).2.1,(tips p hp).2.2.1⟩)
  apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
  rw [pow_add]
  apply lt_of_le_of_lt (Nat.mul_le_mul_left _ ww)
  rwa [pow_succ,mul_assoc] at bound

#print axioms mersenne_sum

end UnitaryCore.Cut
