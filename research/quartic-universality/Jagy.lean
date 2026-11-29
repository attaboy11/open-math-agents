import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Data.Nat.Factorization.Induction

/-!
# Congruences and representations for Will Jagy’s quartic form

Will Jagy posed the integral universality conjecture in MathOverflow 74932.
JeremyDevs formalized the 16 integer coordinates in Left to Solve.
This file proves local universality and formalizes the rotation at 5.
-/

namespace Jagy
open Finset Polynomial
open scoped Pointwise

private theorem fiber_four {p : ℕ} [Fact p.Prime] (u : ZMod p) :
    (univ.filter (fun t : ZMod p => t^4=u)).card ≤ 4 := by
  let P : (ZMod p)[X] := X^4-C u
  apply (Finset.card_le_card (t := P.roots.toFinset) ?_).trans
      ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots_X_pow_sub_C (by decide) _))
  intro x hx
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (Polynomial.X_pow_sub_C_ne_zero (by decide) u)]
  simpa [P,Polynomial.IsRoot, Finset.mem_filter] using sub_eq_zero.mpr (Finset.mem_filter.mp hx).2

private theorem range_four {p : ℕ} [Fact p.Prime] :
    p+3 ≤ 4*(univ.image (fun t : ZMod p => t^4)).card := by
  let A := univ.image (fun t : ZMod p => t^4)
  have hz : (0 : ZMod p) ∈ A := mem_image.mpr ⟨0,mem_univ _,by simp⟩
  have h0 : (univ.filter (fun t : ZMod p => t^4=0)).card = 1 := by
    have : univ.filter (fun t : ZMod p => t^4=0) = {0} := by ext x; simp
    rw [this,card_singleton]
  have hcard : p = ∑ a ∈ A, (univ.filter (fun t : ZMod p => t^4=a)).card := by
    simpa [ZMod.card] using (Finset.card_eq_sum_card_image (s := (univ : Finset (ZMod p))) (f := fun t => t^4))
  have hsplit := Finset.sum_erase_add A (fun a => (univ.filter (fun t : ZMod p => t^4=a)).card) hz
  have hu : (∑ a ∈ A.erase 0, (univ.filter (fun t : ZMod p => t^4=a)).card) ≤
      (A.erase 0).card * 4 := by
    simpa using Finset.sum_le_sum (s := A.erase 0) (fun a _ => fiber_four a)
  rw [card_erase_of_mem hz] at hu
  have hpos : 0 < A.card := Finset.card_pos.mpr ⟨0,hz⟩
  change p+3 ≤ 4*A.card
  omega

/-- Every residue modulo a prime is a sum of four fourth powers. -/
theorem four_fourths_mod_prime {p : ℕ} [hp : Fact p.Prime] (n : ZMod p) :
    ∃ a b c d : ZMod p, a^4+b^4+c^4+d^4=n := by
  let A := univ.image (fun t : ZMod p => t^4)
  have hA : A.Nonempty := ⟨0,mem_image.mpr ⟨0,mem_univ _,by simp⟩⟩
  have h1 := ZMod.cauchy_davenport hp.out hA hA
  have h2 := ZMod.cauchy_davenport hp.out (hA.add hA) (hA.add hA)
  have h0 : p+3 ≤ 4*A.card := range_four
  have h3 : (A+A+(A+A)).card = p := by
    have hu := Finset.card_le_univ (A+A+(A+A))
    rw [ZMod.card] at hu
    have hp0 := hp.out.two_le
    omega
  have hall : A+A+(A+A) = univ := Finset.eq_univ_of_card _ (h3.trans (ZMod.card p).symm)
  have hm : n ∈ A+A+(A+A) := hall ▸ mem_univ _
  rcases Finset.mem_add.mp hm with ⟨u,hu,v,hv,rfl⟩
  rcases Finset.mem_add.mp hu with ⟨a,ha,b,hb,rfl⟩
  rcases Finset.mem_add.mp hv with ⟨c,hc,d,hd,rfl⟩
  rcases mem_image.mp ha with ⟨a,_,rfl⟩
  rcases mem_image.mp hb with ⟨b,_,rfl⟩
  rcases mem_image.mp hc with ⟨c,_,rfl⟩
  rcases mem_image.mp hd with ⟨d,_,rfl⟩
  exact ⟨a,b,c,d,by abel⟩

end Jagy

namespace Jagy

/-- Lift the root 1 of a translated fourth-power equation when 4c is a unit modulo p. -/
theorem lift_odd (p c b n u v : ℤ) (unit : 4*c*u+p*v=1)
    (start : p ∣ n-b-c) (k : ℕ) :
    ∃ x : ℤ, p ∣ x-1 ∧ p^(k+1) ∣ n-b-c*x^4 := by
  induction k with
  | zero => exact ⟨1,by simp,by simpa using start⟩
  | succ k ih =>
    obtain ⟨x,⟨s,hs⟩,⟨t,ht⟩⟩ := ih
    let H := p^k
    let K := p^(k+1)
    let z := t*u
    have hK : K = p*H := by simp [K,H,pow_succ,mul_comm]
    have hx : x=1+p*s := by omega
    refine ⟨x+K*z, ⟨s+H*z,?_⟩, ?_⟩
    · rw [hK,hx]; ring
    refine ⟨t*v - 4*c*t*u*s*(x^2+x+1) -
      c*H*z^2*(6*x^2+4*x*K*z+(K*z)^2), ?_⟩
    rw [pow_succ p (k+1)]
    change n-b-c*(x+K*z)^4 = (K*p)*_
    change n-b-c*x^4=K*t at ht
    rw [hx,hK] at ht ⊢
    dsimp [z]
    linear_combination ht - (p*H*t)*unit

/-- Every residue equal to 1 modulo 16 is a fourth power modulo every power of 2. -/
theorem lift_two (b n : ℤ) (start : 16 ∣ n-b-1) (k : ℕ) :
    ∃ x : ℤ, 2 ∣ x-1 ∧ (16*(2:ℤ)^k) ∣ n-b-x^4 := by
  induction k with
  | zero => exact ⟨1,by simp,by simpa using start⟩
  | succ k ih =>
    obtain ⟨x,⟨s,hs⟩,⟨q,hq⟩⟩ := ih
    let T := (2:ℤ)^k
    have hx : x=1+2*s := by omega
    refine ⟨x+4*T*q, ⟨s+2*T*q,?_⟩, ?_⟩
    · rw [hx];ring
    refine ⟨-q*s*(x^2+x+1) - T*q^2*(3*x^2+8*x*T*q+8*T^2*q^2),?_⟩
    rw [pow_succ (2:ℤ) k]
    change n-b-(x+4*T*q)^4 = 16*(T*2)*_
    change n-b-x^4 = 16*T*q at hq
    rw [hx] at hq ⊢
    linear_combination hq

end Jagy

namespace Jagy
open Finset

def block (w : Fin 4 → ℤ) : ℤ := ∑ i, w i ^ 4
def form (w x y z : Fin 4 → ℤ) : ℤ := block w + 5*block x + 25*block y + 125*block z
def Rep (m : ℕ) (n : ℤ) : Prop := ∃ w x y z, (m:ℤ) ∣ n-form w x y z

private theorem rep_one (n : ℤ) : Rep 1 n := ⟨0,0,0,0,by simp⟩

private theorem unit_twenty {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h5 : p ≠ 5) :
    ∃ u v : ℤ, 4*5*u + (p:ℤ)*v = 1 := by
  have hc : Nat.Coprime 20 p := by
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    change ¬p ∣ 2*2*5
    simp only [hp.dvd_mul, Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2),
      Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)]
    tauto
  obtain ⟨u,v,hu⟩ := hc.isCoprime
  exact ⟨u,v, by push_cast at hu; linarith⟩

theorem rep_odd_prime_power {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h5 : p ≠ 5)
    (k : ℕ) (n : ℤ) : Rep (p^k) n := by
  cases k with
  | zero => simpa using rep_one n
  | succ k =>
    let _ := Fact.mk hp
    obtain ⟨a,b,c,d,h⟩ := four_fourths_mod_prime ((n : ZMod p)-5)
    obtain ⟨a,rfl⟩ := ZMod.intCast_surjective a
    obtain ⟨b,rfl⟩ := ZMod.intCast_surjective b
    obtain ⟨c,rfl⟩ := ZMod.intCast_surjective c
    obtain ⟨d,rfl⟩ := ZMod.intCast_surjective d
    let B := a^4+b^4+c^4+d^4
    have h0 : (p:ℤ) ∣ n-B-5 := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      dsimp [B];push_cast; linear_combination -h
    obtain ⟨u,v,hu⟩ := unit_twenty hp h2 h5
    obtain ⟨x,_,hx⟩ := lift_odd p 5 B n u v hu h0 k
    refine ⟨![a,b,c,d], ![x,0,0,0], 0, 0, ?_⟩
    simpa [form,block, Fin.sum_univ_four,B,sub_sub] using hx

/-- Multiplying the target and modulus by five rotates the blocks, scaling the last coordinates. -/
theorem rep_mul_five {m : ℕ} {n : ℤ} (h : Rep m n) : Rep (5*m) (5*n) := by
  rcases h with ⟨w,x,y,z,t,ht⟩
  refine ⟨fun i => 5*z i,w,x,y,t,?_⟩
  have h5 : block (fun i => 5*z i)=625*block z := by
    simp [block,mul_pow,Finset.mul_sum]
  unfold form at ht ⊢
  rw [h5]
  push_cast
  linear_combination 5*ht

end Jagy

namespace Jagy

private theorem seed_two :
    ∀ r : Fin 16, ∃ a b c d e f : Fin 2,
      16 ∣ (r.val : ℤ)-((a.val:ℤ)^4+(b.val:ℤ)^4+(c.val:ℤ)^4+
        5*(d.val:ℤ)^4+25*(e.val:ℤ)^4+125*(f.val:ℤ)^4)-1 := by decide +kernel

theorem rep_two_power (k : ℕ) (n : ℤ) : Rep (2^k) n := by
  let r : Fin 16 := ⟨(n%16).toNat, by omega⟩
  obtain ⟨a,b,c,d,e,f,hr⟩ := seed_two r
  let B : ℤ := (a.val:ℤ)^4+(b.val:ℤ)^4+(c.val:ℤ)^4+
       5*(d.val:ℤ)^4+25*(e.val:ℤ)^4+125*(f.val:ℤ)^4
  change 16 ∣ (r.val:ℤ)-B-1 at hr
  have he : (r.val:ℤ)=n%16 := by dsimp [r];omega
  obtain ⟨x,_,hx⟩ := lift_two B n (by omega) k
  refine ⟨![x,a.val,b.val,c.val],![d.val,0,0,0],![e.val,0,0,0],![f.val,0,0,0],?_⟩
  have hd : (2:ℤ)^k ∣ 16*2^k := dvd_mul_left _ _
  have hh := hd.trans hx
  push_cast
  obtain ⟨q,hq⟩ := hh
  refine ⟨q,?_⟩
  simp [form,block,Fin.sum_univ_four]
  dsimp [B] at hq
  linear_combination hq

private theorem seed_five :
    ∀ r : Fin 5, r.val≠0 → ∃ a b c : Fin 2,
      5 ∣ (r.val:ℤ)-((a.val:ℤ)^4+(b.val:ℤ)^4+(c.val:ℤ)^4)-1 := by decide +kernel

theorem rep_five_power (k : ℕ) (n : ℤ) : Rep (5^k) n := by
  induction k generalizing n with
  | zero => exact ⟨0,0,0,0,by simp⟩
  | succ k ih =>
    by_cases h : 5 ∣ n
    · obtain ⟨q,rfl⟩ := h
      simpa [pow_succ, Nat.mul_comm] using rep_mul_five (ih q)
    let r : Fin 5 := ⟨(n%5).toNat,by omega⟩
    have he : (r.val:ℤ)=n%5 := by dsimp [r];omega
    obtain ⟨a,b,c,hr⟩ := seed_five r (by omega)
    let B : ℤ := (a.val:ℤ)^4+(b.val:ℤ)^4+(c.val:ℤ)^4
    change 5 ∣ (r.val:ℤ)-B-1 at hr
    obtain ⟨x,_,hx⟩ := lift_odd 5 1 B n 4 (-3) (by decide) (by omega) k
    refine ⟨![x,a.val,b.val,c.val],0,0,0,?_⟩
    push_cast
    convert hx using 1
    simp [form,block,Fin.sum_univ_four,B]
    ring

end Jagy

namespace Jagy

private theorem form_congr (m : ℕ) (w x y z W X Y Z : Fin 4 → ℤ)
    (hw : ∀ i, (W i : ZMod m) = w i) (hx : ∀ i, (X i : ZMod m) = x i)
    (hy : ∀ i, (Y i : ZMod m) = y i) (hz : ∀ i, (Z i : ZMod m) = z i) :
    ((form W X Y Z : ℤ) : ZMod m) = form w x y z := by
  simp [form,block,hw,hx,hy,hz]

private theorem rep_coprime {m l : ℕ} (hc : m.Coprime l) {n : ℤ} (h : Rep m n) (g : Rep l n) :
    Rep (m*l) n := by
  obtain ⟨w,x,y,z,hr⟩ := h
  obtain ⟨W,X,Y,Z,hs⟩ := g
  obtain ⟨u,v,hu⟩ := hc.isCoprime
  let join (a b : Fin 4 → ℤ) (i : Fin 4) := u*m*b i + v*l*a i
  have hm (a b : Fin 4 → ℤ) (i : Fin 4) : (join a b i : ZMod m) = a i := by
    have hh := congrArg (fun t : ℤ => (t : ZMod m)) hu
    push_cast at hh
    simp [join,show (v:ZMod m)*(l:ZMod m)=1 by simpa using hh]
  have hl (a b : Fin 4 → ℤ) (i : Fin 4) : (join a b i : ZMod l) = b i := by
    have hh := congrArg (fun t : ℤ => (t : ZMod l)) hu
    push_cast at hh
    simp [join,show (u:ZMod l)*(m:ZMod l)=1 by simpa using hh]
  let F := form (join w W) (join x X) (join y Y) (join z Z)
  refine ⟨join w W,join x X,join y Y,join z Z,?_⟩
  change ((m*l:ℕ):ℤ) ∣ n-F
  rw [Nat.cast_mul]
  apply IsCoprime.mul_dvd hc.isCoprime
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    dsimp [F]; rw [Int.cast_sub, form_congr m _ _ _ _ _ _ _ _ (hm w W) (hm x X) (hm y Y) (hm z Z),←Int.cast_sub]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hr
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    dsimp [F]; rw [Int.cast_sub, form_congr l _ _ _ _ _ _ _ _ (hl w W) (hl x X) (hl y Y) (hl z Z),←Int.cast_sub]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hs

/-- Every positive modulus and every target admit an integral solution to Jagy's congruence. -/
theorem all_moduli (m : ℕ) (hm : 0 < m) (n : ℤ) : Rep m n := by
  induction m using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow p k hp =>
    by_cases h2 : p=2
    · subst p; exact rep_two_power k n
    by_cases h5 : p=5
    · subst p; exact rep_five_power k n
    exact rep_odd_prime_power hp h2 h5 k n
  | coprime a b ha hb hab ia ib =>
    exact rep_coprime hab (ia (by omega)) (ib (by omega))

#print axioms all_moduli
end Jagy

namespace Jagy

/-- Ordered integer inputs, with all choices of signs included. -/
@[ext] structure Inputs where
  w : Fin 4 → ℤ
  x : Fin 4 → ℤ
  y : Fin 4 → ℤ
  z : Fin 4 → ℤ

def value (a : Inputs) := form a.w a.x a.y a.z

def rotate (a : Inputs) : Inputs := ⟨fun i => 5*a.z i, a.w, a.x, a.y⟩

def unrotate (a : Inputs) : Inputs := ⟨a.x,a.y,a.z,fun i => a.w i / 5⟩

theorem value_rotate (a : Inputs) : value (rotate a)=5*value a := by
  have h : block (fun i => 5*a.z i)=625*block a.z := by
    simp [block,mul_pow,Finset.mul_sum]
  simp only [value,rotate,form,h]
  ring

private theorem zero_fourths : ∀ a b c d : ZMod 5,
    a^4 + b^4 + c^4 + d^4=0 → a=0 ∧ b=0 ∧ c=0 ∧ d=0 := by decide +kernel

private theorem five_first (a : Inputs) (n : ℤ) (h : value a = 5*n) (i : Fin 4) : 5 ∣ a.w i := by
  have hr := congrArg (fun x : ℤ => (x : ZMod 5)) h
  norm_num [value,form,block,Fin.sum_univ_four,ZMod.natCast_self] at hr
  simp only [show (5 : ZMod 5)=0 by decide, show (25 : ZMod 5)=0 by decide,
    show (125 : ZMod 5)=0 by decide, zero_mul, add_zero] at hr
  obtain ⟨h0,h1,h2,h3⟩ := zero_fourths _ _ _ _ hr
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp
  fin_cases i <;> assumption

theorem unrotate_rotate (a : Inputs) : unrotate (rotate a) = a := by
  ext i <;> simp [unrotate,rotate]

theorem rotate_unrotate (a : Inputs) {n : ℤ} (h : value a = 5*n) : rotate (unrotate a) = a := by
  ext i <;> simp [unrotate,rotate,Int.mul_ediv_cancel' (five_first a n h i)]

/-- Jagy's rotation gives a bijection on all ordered, signed representations. -/
def five_equiv (n : ℤ) : {a : Inputs // value a = n} ≃ {a : Inputs // value a = 5*n} where
  toFun a := ⟨rotate a.1,by rw [value_rotate,a.2]⟩
  invFun b := ⟨unrotate b.1,by
    have hh := value_rotate (unrotate b.1)
    rw [rotate_unrotate b.1 b.2,b.2] at hh
    omega⟩
  left_inv a := Subtype.ext (unrotate_rotate a.1)
  right_inv a := Subtype.ext (rotate_unrotate a.1 a.2)

private theorem back (k : ℕ) (n : ℕ) (h : ∃ a : Inputs, value a = ((5^k*n : ℕ) : ℤ)) :
    ∃ a : Inputs, value a = n := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    apply ih
    obtain ⟨a,ha⟩ := h
    have he : value a=5*((5^k*n : ℕ) : ℤ) := by
      rw [ha];push_cast;ring
    exact ⟨(five_equiv _).symm ⟨a,he⟩,((five_equiv _).symm ⟨a,he⟩).2⟩

/-- Universal representability is equivalent to representability above some finite threshold. -/
theorem universal_iff_eventual :
    (∀ n : ℕ, 0 < n → ∃ a : Inputs, value a = n) ↔
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 0 < n → ∃ a : Inputs, value a = n := by
  constructor
  · intro h; exact ⟨0,fun n _ => h n⟩
  rintro ⟨N,hN⟩ n hn
  have hb : N ≤ 5^N := (Nat.lt_pow_self (by decide : 1 < 5)).le
  apply back N n
  exact hN _ (hb.trans (Nat.le_mul_of_pos_right _ hn)) (by positivity)

/-- Positive exceptions through an inclusive bound. -/
noncomputable def exceptions (N : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (N+1)).filter fun n => 0 < n ∧ ¬ ∃ a : Inputs, value a = n

/-- A single counterexample yields at least k+1 distinct exceptions through n·5^k. -/
theorem exceptions_card_ge {n : ℕ} (hn : 0 < n)
    (hex : ¬ ∃ a : Inputs, value a = n) (k : ℕ) :
    k+1 ≤ (exceptions (5^k*n)).card := by
  classical
  let g (j : ℕ) := 5^j*n
  have hg : StrictMono g := fun a b h => Nat.mul_lt_mul_of_pos_right
    (Nat.pow_lt_pow_right (by decide : 1 < 5) h) hn
  have hs : (Finset.range (k+1)).image g ⊆ exceptions (5^k*n) := by
    intro t ht
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ht
    have hle : j ≤ k := by simpa using hj
    have H := hg.monotone hle
    have hg0 : 0 < g j := by dsimp [g]; positivity
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by change g j < g k + 1; omega),
      hg0, fun hr => hex (back j n hr)⟩
  simpa [Finset.card_image_of_injective _ hg.injective] using Finset.card_le_card hs

#print axioms exceptions_card_ge
#print axioms universal_iff_eventual
#print axioms five_equiv
end Jagy
