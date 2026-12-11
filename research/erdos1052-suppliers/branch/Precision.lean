import DivisorCost
/-!
# A growing exclusion gap near half of the binary exponent

Erdős 1052, AaronChapman's H3 of #219757. This builds on the packet
formalism in DivisorCost. As in the single-vertex affine cut, we trace
one vertex to a root, now retaining every even multiplier along that path.
-/
namespace UnitaryCore.Precision
open Finset

/-- A path with d edges gives x + B = A p. At the root, A contains
the other root factors and B is zero. Each descent q+1 = l p
multiplies A by l and adds its old value to B. -/
inductive Path : ℕ → ℕ → ℕ → Prop
| root (a : ℕ) (pos : 0 < a) : Path a 0 0
| step {a b d : ℕ} (h : Path a b d) (l : ℕ) (ge : 2 ≤ l) (ev : Even l) :
    Path (a*l) (b+a) (d+1)

lemma Path.less {a b d : ℕ} (h : Path a b d) : b < a := by
  induction h with
  | root a pos => exact pos
  | @step a b d h l ge ev ih =>
    have := Nat.mul_le_mul_left a ge
    omega

lemma Path.powers {a b d : ℕ} (h : Path a b d) : 2^d ∣ a := by
  induction h with
  | root a pos => simp
  | @step a b d h l ge ev ih =>
    rw [pow_succ]
    exact Nat.mul_dvd_mul ih (even_iff_two_dvd.mp ev)

def Trace (x p : ℕ) : Prop := ∃ a b d, Path a b d ∧ x + b = a*p

/-- Follow parents until a root is reached, by excluding any largest failure. -/
theorem trace {x k j : ℕ} {S : Finset ℕ} (H : Packet x k j S) {p : ℕ}
    (hp : p ∈ S) : Trace x p := by
  classical
  by_contra bad
  let T := S.filter (fun z => ¬Trace x z)
  obtain ⟨v,hv,mx⟩ := exists_max_image T id ⟨p,mem_filter.mpr ⟨hp,bad⟩⟩
  obtain ⟨mem,fail⟩ := mem_filter.mp hv
  have pr := H.prime v mem
  have dvd : v ∣ x * (∏ q ∈ S, (1+q)) := by
    rw [H.eqn]
    exact dvd_mul_of_dvd_right (dvd_prod_of_mem (fun z : ℕ => z) mem) _
  rcases pr.dvd_mul.mp dvd with root|up
  · obtain ⟨a,ea⟩ := root
    have ap : 0 < a := Nat.pos_of_mul_pos_left (by rw [←ea];exact H.positive)
    exact fail ⟨_,_,_,Path.root a ap,by rw [ea];ring⟩
  · obtain ⟨q,hq,d⟩ := (pr.prime.dvd_finsetProd_iff (fun z : ℕ => 1+z)).mp up
    obtain ⟨l,el⟩ := d
    have ov := pr.odd_of_ne_two (by have := H.big v mem; omega)
    have oq := (H.prime q hq).odd_of_ne_two (by have := H.big q hq; omega)
    have ev : Even l := by
      have e : Even (v*l) := by rw [←el];obtain ⟨u,hu⟩ := oq; exact ⟨u+1,by omega⟩
      exact (Nat.even_mul.mp e).resolve_left (Nat.not_even_iff_odd.mpr ov)
    have lp : 0 < l := Nat.pos_of_mul_pos_left (show 0 < v*l by omega)
    have ge : 2 ≤ l := by have := Nat.even_iff.mp ev;omega
    have vq : v < q := by have := Nat.mul_le_mul_left v ge;have := H.big v mem;omega
    have tq : Trace x q := by
      by_contra nq
      exact vq.not_ge (mx q (mem_filter.mpr ⟨hq,nq⟩))
    obtain ⟨a,b,n,h,e⟩ := tq
    refine fail ⟨_,_,_,h.step l ge ev,?_⟩
    rw [show a*l*v = a*(1+q) by rw [el];ring,mul_add,mul_one]
    omega

/-- The triangular sum of the digits still available after each step. -/
def score : ℕ → ℕ → ℕ
| 0, _ => 0
| d+1, t => t + score d (t-1)

lemma triangle (d t : ℕ) :
    2 * score d t + (t-d) * (t-d+1) = t*(t+1) := by
  induction d generalizing t with
  | zero => simp [score]
  | succ d ih =>
    cases t with
    | zero => simpa [score] using ih 0
    | succ t =>
      simp only [score,Nat.succ_sub_succ_eq_sub,Nat.sub_zero]
      nlinarith [ih t]

lemma score_bound (d t : ℕ) : 6 * score d t ≤ (d+t)^2 + d+t := by
  have eq := triangle d t
  by_cases h : d ≤ t
  · obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_sub_cancel_left] at eq
    have aux : (0:ℤ) ≤ ((y:ℤ)-d)*((y:ℤ)-d+1) := by
      rcases le_total (y:ℤ) (d:ℤ) with a|a
      · rcases eq_or_lt_of_le a with b|b
        · rw [b];simp
        exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      · exact mul_nonneg (by omega) (by omega)
    zify at eq ⊢
    nlinarith
  · rw [Nat.sub_eq_zero_of_le (by omega)] at eq
    nlinarith [show t < d by omega]

#print axioms trace
#print axioms score_bound
end UnitaryCore.Precision
namespace UnitaryCore.Precision

/-- At a step too large for another digit of approximation, divisibility
forces the residual to be at least 2^(s+1) times the remaining coefficient. -/
lemma big_step {a b l R u c s t : ℕ} (ab : b<a) (ev : Even l)
    (st : s+t=c) (div : 2^s ∣ u) (up : 0 < u)
    (eq : R+2^c*(b+a)=u*(a*l)) (big : 2*2^c < u*l) :
    2^s*(a*l) ≤ R*2^(t+1) := by
  have a1 : 2^(s+1) ∣ u*l := by
    rw [pow_succ]
    exact Nat.mul_dvd_mul div (even_iff_two_dvd.mp ev)
  have a2 : 2^(s+1) ∣ 2*2^c := by
    rw [←pow_succ']
    exact Nat.pow_dvd_pow _ (by omega)
  have gap := Nat.le_of_dvd (Nat.sub_pos_of_lt big) (Nat.dvd_sub a1 a2)
  have eq' : R+2^c*(b+a)=u*l*a := by rw [eq];ring
  have e : 2^(s+1)*a ≤ R := by
    have add := Nat.mul_le_mul_right a (show 2^(s+1)+2*2^c ≤ u*l by omega)
    nlinarith only [add,eq',Nat.mul_le_mul_left (2^c) ab.le]
  have k : 2*2^c*a ≤ R*2^t := by
    calc
      _ = 2^(s+1)*a*2^t := by rw [←st,pow_add,pow_succ];ring
      _ ≤ _ := Nat.mul_le_mul_right _ e
  calc
    _ ≤ u*(a*l) := Nat.mul_le_mul_right _ (Nat.le_of_dvd up div)
    _ = R+2^c*(b+a) := eq.symm
    _ ≤ R + R*2^t := by nlinarith only [k,Nat.mul_le_mul_left (2^c) ab.le]
    _ ≤ R*2^(t+1) := by
      rw [pow_succ]
      nlinarith only [Nat.mul_le_mul_left R (show 1 ≤ 2^t from Nat.two_pow_pos _)]

/-- Peel the path from the starting prime to the root. For u A − 2^c B = R > 0
the next coefficient is u l − 2^c. Its guaranteed 2-adic valuation rises by
one until c. At a small step this bounds the multiplier in terms of the
remaining precision t. A large step ends the estimate immediately. -/
theorem Path.residual {a b d R u c s t : ℕ} (p : Path a b d)
    (st : s+t=c) (div : 2^s ∣ u) (rp : 0 < R)
    (eq : R+2^c*b=u*a) :
    2^s*a ≤ R*2^(score d t+d) := by
  induction p generalizing s t u with
  | root a pos =>
    have up : 0 < u := Nat.pos_of_mul_pos_right (by omega : 0 < u*a)
    have := Nat.mul_le_mul_right a (Nat.le_of_dvd up div)
    simpa [score] using this.trans (show u*a ≤ R by simpa using eq.symm.le)
  | @step a b d h l ge ev ih =>
    have up : 0 < u := Nat.pos_of_mul_pos_right (by omega : 0 < u*(a*l))
    rw [score]
    by_cases big : 2*2^c < u*l
    · apply (big_step h.less ev st div up eq big).trans
      exact Nat.mul_le_mul_left R (Nat.pow_le_pow_right (by decide) (by omega))
    have small : l ≤ 2^(t+1) := by
      apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos s)
      calc
        _ ≤ u*l := Nat.mul_le_mul_right _ (Nat.le_of_dvd up div)
        _ ≤ 2*2^c := le_of_not_gt big
        _ = 2^s*2^(t+1) := by rw [←st,pow_add,pow_succ];ring
    have ul : 2^c < u*l := by
      by_contra! no
      have eq' : R+2^c*(b+a)=u*l*a := by rw [eq];ring
      nlinarith only [eq',rp,Nat.mul_le_mul_right a no,Nat.zero_le (2^c*b)]
    have new : R+2^c*b=(u*l-2^c)*a := by
      rw [Nat.sub_mul]
      have eq' : R+2^c*(b+a)=u*l*a := by rw [eq];ring
      rw [mul_add] at eq'
      omega
    have a1 : 2^(s+1) ∣ u*l := by
      rw [pow_succ]
      exact Nat.mul_dvd_mul div (even_iff_two_dvd.mp ev)
    have dg : 2^(min (s+1) c) ∣ u*l-2^c :=
      Nat.dvd_sub ((Nat.pow_dvd_pow _ (min_le_left _ _)).trans a1)
        (Nat.pow_dvd_pow _ (min_le_right _ _))
    have prev := ih (s:=min (s+1) c) (t:=t-1) (u:=u*l-2^c) (by omega) dg new
    calc
      _ = (2^s*a)*l := by ring
      _ ≤ (2^(min (s+1) c)*a)*l :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega)))
      _ ≤ (R*2^(score d (t-1)+d))*2^(t+1) := Nat.mul_le_mul prev small
      _ = _ := by rw [mul_assoc,←pow_add];congr 2;omega

#print axioms Path.residual
end UnitaryCore.Precision
namespace UnitaryCore.Precision

/-- Main numerical estimate with M = 2^m and K = 2^c.
If p+1 = M z and 1 + M² K + B = A p, write z A = M K + k.
Then M k = A+B+1. The residual is controlled even for z greater than one. -/
lemma numerical {M K p a b z : ℕ} (ab : b<a) (kp : 0<K) (large : 8 ≤ M)
    (eq : 1+M*M*K+b=a*p) (dv : 1+p=M*z) :
    ∃ k : ℕ, 0<k ∧ k < 3*K ∧ z*a=M*K+k ∧ M*k ≤ 2*a ∧
      (k^2+K)+K*b=(z*k-K)*a := by
  have eq' : M*(z*a)=M*(M*K)+(a+b+1) := by
    calc
      _ = a*(1+p) := by rw [dv];ring
      _ = _ := by rw [mul_add,mul_one,←eq];ring
  have ge : M*K < z*a := Nat.lt_of_mul_lt_mul_left (by omega : M*(M*K)<M*(z*a))
  let k := z*a-M*K
  have ep : z*a=M*K+k := by dsimp [k];omega
  have km : M*k=a+b+1 := by rw [ep,mul_add] at eq';omega
  have kpos : 0<k := Nat.sub_pos_of_lt ge
  have bound : k < 3*K := by
    have zp : 0<z := Nat.pos_of_mul_pos_right (show 0 < z*a by omega)
    have aa : a ≤ z*a := by simpa using Nat.mul_le_mul_right a (show 1 ≤ z from zp)
    by_contra! bad
    have aux := Nat.mul_le_mul_left (M-2) bad
    rw [Nat.sub_mul,Nat.sub_mul] at aux
    have l1 := Nat.mul_le_mul_right (3*K) (show 2 ≤ M by omega)
    have l2 := Nat.mul_le_mul_right k (show 2 ≤ M by omega)
    have ea : M*(3*K) = 3*(M*K) := by ring
    have eb : 2*(3*K) = 6*K := by ring
    have ec : 8*K ≤ M*K := Nat.mul_le_mul_right K large
    omega
  refine ⟨k,kpos,bound,ep,by omega,?_⟩
  have id : (k^2+K)+K*b+K*a = z*k*a := by
    calc
      _ = k^2+K*(M*k) := by rw [km];ring
      _ = k*(M*K+k) := by ring
      _ = _ := by rw [←ep];ring
  rw [Nat.sub_mul]
  omega

lemma cost {d s c t : ℕ} (dd : d ≤ c+1) (ss : s=min d c) (st : s+t=c) :
    6 * (score d t + d) ≤ c^2 + c + 6*s + 6 := by
  have e := score_bound d t
  by_cases h : d ≤ c
  · have ds : d=s := by omega
    rw [show d+t=c by omega] at e
    omega
  · have z : t=0 := by omega
    have f := triangle d t
    rw [z] at f ⊢
    simp only [Nat.zero_sub,zero_mul,add_zero] at f
    omega

/-- Uniform bound for every vertex, independent of odd factors of p+1. -/
theorem trace_gap {m c p : ℕ} (tr : Trace (1+2^(2*m+c)) p) (big : 3 ≤ m)
    (dv : 2^m ∣ 1+p) : 6*m ≤ c^2 + 7*c + 24 := by
  obtain ⟨z,dz⟩ := dv
  obtain ⟨a,b,d,h,eq⟩ := tr
  rw [pow_add,show (2:ℕ)^(2*m)=2^m*2^m by rw [two_mul,pow_add]] at eq
  have large : 8 ≤ 2^m := Nat.pow_le_pow_right (by decide : 0 < 2) big
  obtain ⟨k,kp,kl,za,mk,id⟩ := numerical h.less (Nat.two_pow_pos c) large eq dz
  have lift (i : ℕ) (di : i ≤ d) (ic : i ≤ m+c) : 2^i ∣ k := by
    have dd := (Nat.pow_dvd_pow 2 di).trans h.powers
    have dza := dvd_mul_of_dvd_right dd z
    rw [za] at dza
    exact (Nat.dvd_add_right (by rw [←pow_add]; exact Nat.pow_dvd_pow 2 ic)).mp dza
  have dd : d ≤ c+1 := by
    by_contra! g
    have v := Nat.le_of_dvd kp (lift (c+2) g (by omega))
    rw [pow_add] at v
    norm_num at v
    omega
  let s := min d c
  let t := c-s
  have st : s+t=c := by dsimp [s,t];omega
  have div : 2^s ∣ z*k-2^c := Nat.dvd_sub (dvd_mul_of_dvd_right
    (lift s (min_le_left _ _) (by omega)) z) (Nat.pow_dvd_pow 2 (min_le_right _ _))
  have rr := h.residual st div (by positivity) id
  have bound : k^2+2^c ≤ 2^(c+2)*k := by
    rw [pow_add]
    nlinarith only [Nat.mul_le_mul_right k kl.le, Nat.mul_le_mul_left (2^c)
      (show 1 ≤ k from kp)]
  have bound' : 2^(s+m)*k ≤ 2^(c+3+(score d t+d))*k := calc
    _ = 2^s*(2^m*k) := by rw [pow_add,mul_assoc]
    _ ≤ 2^s*(2*a) := Nat.mul_le_mul_left _ mk
    _ = 2*(2^s*a) := by ring
    _ ≤ 2*((k^2+2^c)*2^(score d t+d)) := Nat.mul_le_mul_left 2 rr
    _ ≤ 2*((2^(c+2)*k)*2^(score d t+d)) :=
      Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ bound)
    _ = _ := by rw [pow_add,show c+3=c+2+1 by omega,pow_succ];ring
  have cmp := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (Nat.le_of_mul_le_mul_right bound' kp)
  have final := cost dd (show s=min d c by rfl) st
  omega

theorem packet_gap {m c p j k : ℕ} {S : Finset ℕ}
    (H : Packet (1+2^(2*m+c)) k j S)
    (hp : p ∈ S) (dv : 2^m ∣ 1+p) : 6*m ≤ c^2 + 7*c + 24 := by
  by_cases large : 3 ≤ m
  · exact trace_gap (trace H hp) large dv
  · omega

#print axioms packet_gap

/-- Square-root gap when the binary exponent is at least twelve. -/
theorem successor_gap {m r p j k : ℕ} {S : Finset ℕ}
    (H : Packet (1+2^r) k j S) (large : 12 ≤ r)
    (hp : p ∈ S) (dv : 2^m ∣ 1+p) :
    2*m ≤ r ∧ 3*r+1 ≤ (r-2*m+5)^2 := by
  have h (a : ℕ) (le : a ≤ m) (small : 2*a ≤ r) :
      3*r+1 ≤ (r-2*a+5)^2 := by
    let c := r-2*a
    have id : r=2*a+c := by dsimp [c];omega
    have pkt : Packet (1+2^(2*a+c)) k j S := by rw [←id];exact H
    have gap := packet_gap (m:=a) pkt hp ((Nat.pow_dvd_pow 2 le).trans dv)
    change 3*r+1 ≤ (c+5)^2
    nlinarith only [gap,id]
  have half : 2*m ≤ r := by
    by_contra! bad
    have goal := h (r/2) (by omega) (by omega)
    have upper := Nat.pow_le_pow_left (show r-2*(r/2)+5 ≤ 6 by omega) 2
    norm_num at upper
    omega
  exact ⟨half,h m le_rfl half⟩

#print axioms successor_gap
end UnitaryCore.Precision
