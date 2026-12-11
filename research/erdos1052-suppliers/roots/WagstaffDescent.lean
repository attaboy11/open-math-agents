import Full

/-!
# Deleting a Wagstaff root without losing a Mersenne leaf

Partial progress on AaronChapman's H3 of #219757. This section builds on
the packet decomposition in DivisorCost.lean. All exponents and supports
in the descent are finite. No existence of large Wagstaff primes is assumed.
-/
namespace UnitaryCore
open Finset

/-- A binary source whose third is prime has one root above three.
Its successor has 2-adic valuation exactly two, and its odd part
is exactly the third of the binary source two exponents earlier. -/
lemma wagstaff_identity {a q : ℕ} (ha : 3 ≤ a) (he : 1+2^(a+2) = 3*q) :
    3 < q ∧ 3*(1+q) = 4*(1+2^a) ∧ ordCompl[2] (1+q) ≠ 1 := by
  rw [pow_add, show (2:ℕ)^2=4 by decide] at he
  have hi : 8 ≤ 2^a := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) ha
  refine ⟨by omega,by omega,?_⟩
  intro hu
  let m := (1+q).factorization 2
  have eq : 2^m = 1+q := by
    simpa only [hu, Nat.mul_one] using Nat.ordProj_mul_ordCompl_eq_self (1+q) 2
  have lm : 3 ≤ m := by
    by_contra! small
    have := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show m ≤ 2 by omega)
    omega
  have d8 : 8 ∣ 1+q := eq ▸ (pow_dvd_pow 2 lm : 8 ∣ (2:ℕ)^m)
  have d2 : 2 ∣ (2:ℕ)^a := dvd_pow_self 2 (by omega)
  omega

/-- Delete the Wagstaff prime from a packet, allowing any extra source x. -/
theorem Packet.wagstaff {a q x k j : ℕ} {S : Finset ℕ}
    (H : Packet ((1+2^(a+2))*x) (k+2) j S)
    (ha : 3 ≤ a) (pr : q.Prime) (he : 1+2^(a+2) = 3*q) :
    q ∈ S ∧ Packet ((1+2^a)*x) k j (S.erase q) ∧ leaves (S.erase q) = leaves S := by
  obtain ⟨big,step,nleaf⟩ := wagstaff_identity ha he
  have mem := H.source pr big (dvd_mul_of_dvd_left (he.symm ▸ dvd_mul_left q 3 : q ∣ 1+2^(a+2)) x)
  refine ⟨mem, ⟨fun p h => H.prime p (mem_of_mem_erase h),
    fun p h => H.big p (mem_of_mem_erase h),?_⟩,?_⟩
  · apply Nat.eq_of_mul_eq_mul_left (show 0 < 4*q from Nat.mul_pos (by decide) pr.pos)
    have eq := H.eqn
    rw [he, ← mul_prod_erase S (fun p : ℕ => 1+p) mem,
      ← mul_prod_erase S (fun p : ℕ => p) mem, pow_add, show (2:ℕ)^2=4 by decide] at eq
    calc
      _ = q*x*(3*(1+q))*(∏ p ∈ S.erase q, (1+p)) := by rw [step]; ring
      _ = 3*q*x*((1+q)*(∏ p ∈ S.erase q, (1+p))) := by ring
      _ = _ := by rw [eq]; ring
  · unfold leaves
    rw [filter_erase,erase_eq_of_notMem]
    exact fun h => nleaf (mem_filter.mp h).2

/-- In a whole support the new packet gives the full forest conditions again. -/
theorem Forest.wagstaff_descent {a q e : ℕ} {S : Finset ℕ}
    (H : Forest e (a+2) S)
    (ha : 3 ≤ a) (pr : q.Prime) (he : 1+2^(a+2) = 3*q) :
    q ∈ S ∧ Forest e a (S.erase q) ∧ leaves (S.erase q) = leaves S := by
  obtain ⟨mp,P,eq⟩ := H.whole.wagstaff (k:=a+1) ha pr he
  refine ⟨mp,⟨⟨⟨P.prime,?_,P.eqn⟩,?_⟩,P.big⟩,eq⟩
  · intro p hp h2 h3 d
    exact P.source hp (by have := hp.two_le; omega) (dvd_mul_of_dvd_right d _)
  · intro p hp h2 h3 d
    exact P.source hp (by have := hp.two_le; omega) (dvd_mul_of_dvd_left d _)

#print axioms Packet.wagstaff
#print axioms Forest.wagstaff_descent
end UnitaryCore

/-!
# Reducing moving prime packets to composite quotients

Minimize the three-adic cost among unbounded families of binary packets
inside genuine finite forests. For this minimum cost all sufficiently large
binary exponents in the packet class must be prime. Indeed, a large
composite exponent would have a large proper divisor and hence a
cheaper binary subpacket by the earlier jump-cost theorem. Now two
successive deletions would give three large odd primes spaced two apart.
-/
namespace UnitaryCore
open Finset

/-- A packet may have been obtained by deletion of roots. Its support
is still contained in a forest for the same ternary exponent. -/
def Fits (e j a : ℕ) : Prop :=
  Odd a ∧ j < e ∧ ∃ k T, Packet (1+2^a) k j T ∧
    ∃ b S, Odd b ∧ Forest e b S ∧ T ⊆ S

def AbundantIndices (e m : ℕ) : Prop :=
  ∀ n : ℕ, ∃ a j, n ≤ a ∧ j ≤ m ∧ Fits e j a

lemma Huge.fits {e : ℕ} (H : Huge e) (he : 0 < e) (ev : Even e) :
    AbundantIndices e e := by
  intro n
  obtain ⟨a,S,na,ha,F⟩ := H n
  obtain ⟨T,U,sub,_,_,_,k,j,_,le,P,Q⟩ := F.whole.split
  have := Q.ternary_cost he ev
  exact ⟨a,j,na,le,ha,by omega,k,T,P,a,S,ha,F,sub⟩

lemma Fits.proper {e j a u v : ℕ} (H : Fits e j a)
    (hu : 3 ≤ u) (hv : 3 ≤ v) (factor : u*v=a) : ∃ l < j, Fits e l u := by
  obtain ⟨ha,le,k,T,P,b,S,ob,F,sub⟩ := H
  have du : u ∣ a := ⟨v,factor.symm⟩
  have ou := ha.of_dvd_nat du
  obtain ⟨x,hx⟩ := nested_seed ha du
  rw [hx] at P
  obtain ⟨U,V,st,_,_,_,i,l,_,_,A,B⟩ := P.split
  have t := B.jump_cost ou hu hv (by rw [factor]; exact hx.symm)
  exact ⟨l,by omega,ou,by omega,i,U,A,b,S,ob,F,st.trans sub⟩

lemma packet_cost_two {e a k j : ℕ} {T : Finset ℕ}
    (P : Packet (1+2^a) k j T) (lt : j < e) (big : 2*e+2 ≤ a) : 2 ≤ k := by
  have le := P.abundance_one
  have low : 1+2^a ≤ (2:ℕ)^k*3^j := by
    rw [abundance,one_le_div (by positivity)] at le
    exact_mod_cast le
  by_contra! small
  have cmp : (3:ℕ)^j ≤ 2^(2*e) := by
    rw [pow_mul]
    exact (Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) j).trans
      (Nat.pow_le_pow_right (by decide) lt.le)
  have h := Nat.mul_le_mul_left (2^k) cmp
  rw [← pow_add] at h
  have lift : (2:ℕ)^(k+2*e) ≤ 2^a := Nat.pow_le_pow_right (by decide) (by omega)
  omega

lemma Fits.down {e j a : ℕ} (H : Fits e j (a+2))
    (ha : 3 ≤ a) (big : 2*e+2 ≤ a+2)
    (pr : Nat.Prime ((1+2^(a+2))/3)) : Fits e j a := by
  obtain ⟨odd,lt,k,T,P,b,S,ob,F,sub⟩ := H
  have dv : 3 ∣ 1+2^(a+2) := by simpa using nested_seed odd (one_dvd _)
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' (packet_cost_two P lt big)
  have P' : Packet ((1+2^(a+2))*1) (i+2) j T := by simpa using P
  obtain ⟨_,Q,_⟩ := P'.wagstaff ha pr (Nat.mul_div_cancel' dv).symm
  rw [mul_one] at Q
  have oa : Odd a := by rw [Nat.odd_iff] at odd ⊢; omega
  exact ⟨oa,lt,i,_,Q,b,S,ob,F,(erase_subset _ _).trans sub⟩

lemma packet_moving {e j r k b : ℕ} {T S : Finset ℕ}
    (rOdd : Odd r) (lt : j < e) (P : Packet (1+2^r) k j T)
    (ob : Odd b) (F : Forest e b S) (sub : T ⊆ S)
    (hr : r.Prime) (big : 2*e+2 ≤ r) :
    ∃ h, k = r-h ∧ Moving e j h r T := by
  have cmp : invAb S ≤ invAb T := Finset.prod_le_prod_of_subset_of_le_one
    sub (fun q h => (ratio_pos (F.large q h)).le) (fun _ _ _ => ratio_le _)
  rw [F.whole.invAb_eq, P.invAb_eq] at cmp
  have fp := F.abundance_lt
  rw [abundance, div_lt_iff₀ (by positivity)] at fp
  have gt : 1/2 < (↑((1+2^b)*(1+3^e) : ℕ) : ℚ) / (2^(b+1)*3^e) := by
    rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
    linarith only [fp]
  have hi : abundance (1+2^r) k j < 2 := by
    have h := gt.trans_le cmp
    rw [div_lt_div_iff₀ (by norm_num) (by positivity)] at h
    rw [abundance,div_lt_iff₀ (by positivity)]
    linarith only [h]
  have k2 := packet_cost_two P lt big
  have jp := P.source3 (show 3 ∣ 1+2^r by simpa using nested_seed rOdd (one_dvd r))
  have le := P.abundance_one
  have up : (2:ℕ)^k*3^j < 2*(1+2^r) := by
    rw [abundance,div_lt_iff₀ (by positivity)] at hi
    exact_mod_cast hi
  have low : 1+2^r ≤ (2:ℕ)^k*3^j := by
    rw [abundance,one_le_div (by positivity)] at le
    exact_mod_cast le
  have kr : k ≤ r := by
    by_contra! g
    have u : (2:ℕ)^(r+1) ≤ 2^k := Nat.pow_le_pow_right (by decide) g
    have three : 3 ≤ (3:ℕ)^j := Nat.pow_le_pow_right (by decide : 0 < (3:ℕ)) jp
    have h := Nat.mul_le_mul u three
    rw [pow_succ] at h
    have : 0 < (2:ℕ)^r := by positivity
    omega
  let h := r-k
  have id : (2:ℕ)^k*2^h = 2^r := by rw [← pow_add,Nat.add_sub_of_le kr]
  have gap : (2:ℕ)^h < 3^j := by
    by_contra! b
    have := Nat.mul_le_mul_left (2^k) b
    omega
  have top : (3:ℕ)^j < 2^(h+1) := by
    have ne : (3:ℕ)^j ≠ 2^(h+1) := by
      intro eq
      have dv : 3 ∣ 2^(h+1) := eq ▸ dvd_pow_self 3 (by omega : j ≠ 0)
      exact (by decide : ¬3 ∣ (2:ℕ)) (Nat.prime_three.dvd_of_dvd_pow dv)
    by_contra! b
    have hg : (2:ℕ)^(h+1)+1 ≤ 3^j := by omega
    have w := Nat.mul_le_mul_left (2^k) hg
    rw [mul_add,mul_one,pow_succ,← mul_assoc,id] at w
    have a4 : 4 ≤ (2:ℕ)^k := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) k2
    omega
  refine ⟨h,by unfold h; omega,hr,rOdd,Nat.sub_le _ _,⟨jp,by omega⟩,⟨gap,top⟩,?_,?_,⟨b,S,F,sub⟩⟩
  · rwa [show r-h=k by unfold h; omega]
  intro n
  exact (card_le_card (filter_subset_filter _ sub)).trans (F.prefix_bound ob n)

lemma Fits.moving {e j r : ℕ} (H : Fits e j r) (hr : r.Prime) (big : 2*e+2 ≤ r) :
    ∃ h T, Moving e j h r T := by
  obtain ⟨rOdd,lt,k,T,P,b,S,ob,F,sub⟩ := H
  obtain ⟨h,_,M⟩ := packet_moving rOdd lt P ob F sub hr big
  exact ⟨h,T,M⟩

end UnitaryCore

namespace UnitaryCore
open Finset

structure CriticalCost (e j : ℕ) : Prop where
  frequent : AbundantIndices e j
  cheaper : ∀ i < j, ¬ AbundantIndices e i

lemma CriticalCost.prime_cutoff {e j : ℕ} (H : CriticalCost e j) :
    ∃ N, ∀ a i, N ≤ a → i ≤ j → Fits e i a → i = j ∧ Nat.Prime a := by
  have small : ∃ n, ∀ a i, n ≤ a → i < j → ¬ Fits e i a := by
    by_contra! nosmall
    obtain ⟨_,i,_,ij,_⟩ := nosmall 0
    apply H.cheaper (j-1) (by omega)
    intro m
    obtain ⟨a,l,ma,lj,hit⟩ := nosmall m
    exact ⟨a,l,ma,by omega,hit⟩
  obtain ⟨n,bounded⟩ := small
  refine ⟨n*n+n+3,?_⟩
  intro a i na ij P
  have eq : i = j := le_antisymm ij (by
    by_contra! lo
    exact bounded a i (by omega) lo P)
  refine ⟨eq,?_⟩
  by_contra bad
  obtain ⟨u,v,ul,vl,eqn⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega : 2 ≤ a)).mp bad
  have up : 3 ≤ u := by
    have ou := Nat.odd_iff.mp (P.1.of_dvd_nat (show u ∣ a from ⟨v,eqn.symm⟩))
    by_contra! low
    rw [show u = 1 by omega,one_mul] at eqn
    omega
  have vp : 3 ≤ v := by
    have ov := Nat.odd_iff.mp (P.1.of_dvd_nat (show v ∣ a from ⟨u,by rw [mul_comm,eqn]⟩))
    by_contra! low
    rw [show v = 1 by omega,mul_one] at eqn
    omega
  obtain ⟨l,li,F⟩ := P.proper up vp eqn
  obtain ⟨t,ti,G⟩ := P.proper vp up (by rw [mul_comm,eqn])
  have un : u < n := lt_of_not_ge (fun ge => bounded u l ge (by omega) F)
  have vn : v < n := lt_of_not_ge (fun ge => bounded v t ge (by omega) G)
  have := Nat.mul_le_mul un.le vn.le
  omega

lemma CriticalCost.non_wagstaff {e j : ℕ} (H : CriticalCost e j) (n : ℕ) :
    ∃ r, n ≤ r ∧ Fits e j r ∧ r.Prime ∧ 2*e+2 ≤ r ∧ ¬Nat.Prime ((1+2^r)/3) := by
  obtain ⟨N,cutoff⟩ := H.prime_cutoff
  obtain ⟨r,i,hi,ij,F⟩ := H.frequent (n+N+2*e+12)
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ r by omega)
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ r by omega)
  obtain ⟨rfl,pr⟩ := cutoff (r+2+2) i (by omega) ij F
  by_cases first : Nat.Prime ((1+2^(r+2+2))/3)
  · have G := F.down (by omega) (by omega) first
    have pg := (cutoff (r+2) i (by omega) le_rfl G).2
    refine ⟨r+2,by omega,G,pg,by omega,?_⟩
    intro second
    have K := G.down (by omega) (by omega) second
    have pk := (cutoff r i (by omega) le_rfl K).2
    have avoid : ∀ p : ℕ, p.Prime → 3 < p → ¬ 3 ∣ p := by
      intro p prime big d
      rcases (Nat.dvd_prime prime).mp d with h|h <;> omega
    have a := avoid _ pr (by omega)
    have b := avoid _ pg (by omega)
    have c := avoid _ pk (by omega)
    omega
  · exact ⟨r+2+2,by omega,F,pr,by omega,first⟩

def ManyComposite (e j h : ℕ) : Prop :=
  ∀ n : ℕ, ∃ r : ℕ, ∃ T : Finset ℕ, n ≤ r ∧ Moving e j h r T ∧ ¬ Nat.Prime ((1+2^r)/3)

theorem CriticalCost.many_composite {e j : ℕ} (H : CriticalCost e j) :
    ∃ h, ManyComposite e j h := by
  obtain ⟨r,_,F,pr,big,_⟩ := H.non_wagstaff 0
  obtain ⟨h,T,M⟩ := F.moving pr big
  refine ⟨h,fun n => ?_⟩
  obtain ⟨s,ns,G,ps,bs,nw⟩ := H.non_wagstaff n
  obtain ⟨k,U,P⟩ := G.moving ps bs
  have eq : k=h := by
    rcases lt_trichotomy k h with less|eq|more
    · have a : (2:ℕ)^(k+1) ≤ 2^h := Nat.pow_le_pow_right (by decide) less
      exact False.elim ((not_lt.mpr a) (lt_trans M.shift.1 P.shift.2))
    · exact eq
    · have a : (2:ℕ)^(h+1) ≤ 2^k := Nat.pow_le_pow_right (by decide) more
      exact False.elim ((not_lt.mpr a) (lt_trans P.shift.1 M.shift.2))
  exact ⟨s,U,ns,eq ▸ P,nw⟩

theorem failure_many_composite (fail : ¬ H3) :
    ∃ e j h, Eligible e ∧ CriticalCost e j ∧ ManyComposite e j h := by
  classical
  obtain ⟨e,he,H⟩ := failure_huge fail
  have ex : ∃ j, AbundantIndices e j :=
    ⟨e,H.fits (by have := he.1; omega) he.2.1⟩
  have mini : CriticalCost e (Nat.find ex) :=
    ⟨Nat.find_spec ex,fun _ ij => Nat.find_min ex ij⟩
  obtain ⟨h,t⟩ := mini.many_composite
  exact ⟨e,Nat.find ex,h,he,mini,t⟩

#print axioms CriticalCost.prime_cutoff
#print axioms CriticalCost.non_wagstaff
#print axioms failure_many_composite
end UnitaryCore

/-!
# Explicit roots in the moving packets

Given a nonprime Wagstaff quotient at a large prime exponent, there
are two distinct moving roots. One root is 3 modulo 8. Each root is 1
modulo twice the moving exponent. A uniform ceiling on every vertex
then follows, since the roots must fit together in the same source.
-/
namespace UnitaryCore
open Finset

lemma Packet.no_square_source {x k j p : ℕ} {T : Finset ℕ}
    (H : Packet x k j T) (pr : p.Prime) (lp : 3 < p) : ¬p*p ∣ x := by
  intro div
  have d : p*p ∣ 2^k*3^j*(∏ v ∈ T, v) := by
    rw [← H.eqn]
    exact dvd_mul_of_dvd_left div _
  have c2 : p.Coprime 2 := (Nat.coprime_primes pr (by decide)).mpr (by omega)
  have c3 : p.Coprime 3 := (Nat.coprime_primes pr (by decide)).mpr (by omega)
  have c := (c2.pow_right k).mul_right (c3.pow_right j)
  have sq : Squarefree (∏ v ∈ T, v) := by
    apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro v hv w hw diff
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (H.prime _ hv) (H.prime _ hw)).mpr diff)
    · exact fun v hv => (H.prime v hv).prime.squarefree
  exact Nat.squarefree_iff_prime_squarefree.mp sq p pr ((c.mul_left c).dvd_of_dvd_mul_left d)

lemma Packet.largest_root {x k j : ℕ} {T : Finset ℕ}
    (H : Packet x k j T) (ht : T.Nonempty) : T.max' ht ∣ x := by
  let p := T.max' ht
  have mp : p ∈ T := T.max'_mem ht
  have pr := H.prime p mp
  have d : p ∣ x*(∏ q ∈ T, (1+q)) := by
    rw [H.eqn]
    exact dvd_mul_of_dvd_right (dvd_prod_of_mem (fun n : ℕ => n) mp) _
  apply (pr.dvd_mul.mp d).resolve_right
  intro dv
  obtain ⟨q,mq,qd⟩ := (pr.prime.dvd_finsetProd_iff (fun n : ℕ => 1+n)).mp dv
  have big := H.big p mp
  have po := pr.odd_of_ne_two (by omega)
  have qo := Nat.odd_iff.mp ((H.prime q mq).odd_of_ne_two (by have := H.big q mq; omega))
  have twice := (Nat.coprime_two_left.mpr po).mul_dvd_of_dvd_of_dvd (by omega : 2 ∣ 1+q) qd
  have bound := Nat.le_of_dvd (by omega : 0 < 1+q) twice
  have le : q ≤ p := le_max' T q mq
  omega

lemma Moving.root_order {e j h r p : ℕ} {T : Finset ℕ}
    (M : Moving e j h r T) (hr : 3 < r)
    (pr : p.Prime) (div : p ∣ (1+2^r)/3) :
    p ∈ T ∧ idx p = r ∧ 2*r ∣ p-1 ∧ 2*r+1 ≤ p := by
  have non : ¬ 3 ∣ r := by
    intro d
    rcases (Nat.dvd_prime M.prime).mp d with g|g <;> omega
  have cf := cofactor_eq r M.odd
  rw [padicValNat.eq_zero_of_not_dvd non,show (3:ℕ)^(1+0)=3 by decide] at cf
  rw [← cf,Nat.mul_div_cancel_left _ (by decide : 0 < (3:ℕ))] at div
  have mem : p ∈ (cofactor r).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨pr,div,(cofactor_odd M.odd).pos.ne'⟩
  obtain ⟨_,big,dp⟩ := (mem_cofactor M.odd).mp mem
  have eq : idx p = r := by
    rcases (Nat.dvd_prime M.prime).mp dp with one|eq
    · have d := (order_test odd_one p).mp (dvd_of_eq one)
      have le := Nat.le_of_dvd (by decide : 0 < 1+2^1) d
      omega
    · exact eq
  let : Fact p.Prime := ⟨pr⟩
  have nz : -(2 : ZMod p) ≠ 0 := by
    apply neg_ne_zero.mpr
    intro z
    have d := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using z)
    exact big.not_ge ((Nat.le_of_dvd (by decide : 0 < 2) d).trans (by decide))
  have d : idx p ∣ p-1 := ZMod.orderOf_dvd_card_sub_one nz
  rw [eq] at d
  have po := Nat.odd_iff.mp (pr.odd_of_ne_two (by omega))
  have twice := (Nat.coprime_two_left.mpr M.odd).mul_dvd_of_dvd_of_dvd (by omega : 2 ∣ p-1) d
  have le := Nat.le_of_dvd (by omega : 0 < p-1) twice
  exact ⟨M.packet.source pr big (div.trans (cofactor_div r)),eq,twice,by omega⟩

lemma Moving.another_root {e j h r p : ℕ} {T : Finset ℕ}
    (M : Moving e j h r T) (hr : 3 < r) (nw : ¬ Nat.Prime ((1+2^r)/3))
    (pr : p.Prime) (div : p ∣ (1+2^r)/3) :
    ∃ q ∈ T, p ≠ q ∧ idx q = r ∧ 2*r ∣ q-1 ∧ 2*r+1 ≤ q ∧ p*q ∣ (1+2^r)/3 := by
  obtain ⟨mp,_,_,_⟩ := M.root_order hr pr div
  have third : 3 ∣ 1+2^r := by simpa using nested_seed M.odd (one_dvd _)
  obtain ⟨v,hv⟩ := div
  have ne : v ≠ 1 := by
    intro hv1
    apply nw
    rwa [hv,hv1,mul_one]
  obtain ⟨q,qr,dq⟩ := Nat.exists_prime_and_dvd ne
  have dv : p*q ∣ (1+2^r)/3 := by rw [hv]; exact Nat.mul_dvd_mul_left p dq
  obtain ⟨mq,oq,sq,lq⟩ := M.root_order hr qr ((dvd_mul_left q p).trans dv)
  refine ⟨q,mq,?_,oq,sq,lq,dv⟩
  rintro rfl
  exact M.packet.no_square_source pr (M.packet.big p mp) (dv.trans (Nat.div_dvd_of_dvd third))

theorem Moving.root_pair {e j h r : ℕ} {T : Finset ℕ}
    (M : Moving e j h r T) (hr : 3 < r) (nw : ¬Nat.Prime ((1+2^r)/3)) :
    ∃ p ∈ T, ∃ q ∈ T, p ≠ q ∧ p%8 = 3 ∧ idx p = r ∧ idx q = r ∧
       2*r ∣ p-1 ∧ 2*r ∣ q-1 ∧ 2*r+1 ≤ p ∧ 2*r+1 ≤ q ∧ p*q ∣ (1+2^r)/3 := by
  have third : 3 ∣ 1+2^r := by simpa using nested_seed M.odd (one_dvd _)
  have h := Nat.mul_div_cancel' third
  have d4 : 4 ∣ (2:ℕ)^r := pow_dvd_pow 2 (show 2 ≤ r by omega)
  obtain ⟨p,pp,dp,n4⟩ := nontrivial_factor (m:=4) (n:=(1+2^r)/3) (by decide) (by omega) (by omega)
  obtain ⟨mp,op,sp,lp⟩ := M.root_order hr pp dp
  have odd := Nat.odd_iff.mp (pp.odd_of_ne_two (by omega))
  have res := binary_residue pp (by omega) (dp.trans (Nat.div_dvd_of_dvd third))
  obtain ⟨q,mq,ne,oq,sq,lq,dv⟩ := M.another_root hr nw pp dp
  exact ⟨p,mp,q,mq,ne,res,op,oq,sp,sq,lp,lq,dv⟩

theorem Moving.vertex_ceiling {e j h r : ℕ} {T : Finset ℕ}
    (M : Moving e j h r T) (hr : 3 < r) (nw : ¬Nat.Prime ((1+2^r)/3)) :
    ∀ p ∈ T, 3 * p * (2*r+1) ≤ 1+2^r := by
  intro p mp
  have ne : T.Nonempty := ⟨p,mp⟩
  let z := T.max' ne
  have mz : z ∈ T := T.max'_mem ne
  have dz : z ∣ (1+2^r)/3 := by
    obtain ⟨x,hx,P⟩ := M.quotient
    rw [← hx, Nat.mul_div_cancel_left _ (by decide : 0 < (3:ℕ))]
    exact P.largest_root ne
  obtain ⟨q,_,_,_,_,lq,dv⟩ := M.another_root hr nw (M.packet.prime z mz) dz
  have third : 3 ∣ 1+2^r := by simpa using nested_seed M.odd (one_dvd _)
  have hd : 3 * (z*q) ∣ 1+2^r := by
    simpa only [Nat.mul_div_cancel' third] using Nat.mul_dvd_mul_left 3 dv
  have hl : p ≤ z := le_max' _ _ mp
  rw [mul_assoc]
  exact (Nat.mul_le_mul_left 3 (Nat.mul_le_mul hl lq)).trans (Nat.le_of_dvd (by positivity) hd)

#print axioms Moving.root_pair
#print axioms Moving.vertex_ceiling
end UnitaryCore

/-!
# Interior binary seeds at a critical cost

A packet at any vertex uses at most the three-adic budget of the
source with the initial factor of three already removed. Thus an
embedded large Wagstaff prime forces a subpacket with exactly the
ambient three-adic cost and the same dyadic shift.
-/
namespace UnitaryCore
open Finset

lemma Packet.subtree {x k j p : ℕ} {T : Finset ℕ}
    (H : Packet x k j T) (mp : p ∈ T) :
    ∃ V ⊆ T, ∃ i l, l ≤ j ∧ Packet p i l V := by
  induction T using Finset.strongInductionOn generalizing x with
  | _ T ih =>
    have ne : T.Nonempty := ⟨p,mp⟩
    let z := T.max' ne
    have mz : z ∈ T := T.max'_mem ne
    have dz : z ∣ x := H.largest_root ne
    obtain ⟨y,eq⟩ := dz
    rw [eq] at H
    by_cases same : p = z
    · obtain ⟨V,U,sub,_,_,_,i,l,_,le,A,_⟩ := H.split
      exact ⟨V,sub,i,l,le,same.symm ▸ A⟩
    have Q : Packet ((1+z)*y) k j (T.erase z) := by
      refine ⟨fun t h => H.prime t (mem_of_mem_erase h),fun t h => H.big t (mem_of_mem_erase h),?_⟩
      apply Nat.eq_of_mul_eq_mul_left (H.prime z mz).pos
      have f := H.eqn
      rw [← mul_prod_erase T (fun t : ℕ => 1+t) mz,
          ← mul_prod_erase T (fun t : ℕ => t) mz] at f
      convert f using 1 <;> ring
    obtain ⟨V,sub,i,l,le,P⟩ := ih _ (erase_ssubset mz) Q (mem_erase.mpr ⟨same,mp⟩)
    exact ⟨V,sub.trans (erase_subset _ _),i,l,le,P⟩

structure CriticalCut (e j N : ℕ) : Prop where
  size : 2*e+10 ≤ N
  test : ∀ a i, N ≤ a → i ≤ j → Fits e i a → i = j ∧ Nat.Prime a

lemma CriticalCost.cut {e j : ℕ} (H : CriticalCost e j) : ∃ N, CriticalCut e j N := by
  obtain ⟨N,t⟩ := H.prime_cutoff
  exact ⟨N+2*e+10,by omega,fun a i big => t a i (by omega)⟩

structure Selected (e j h r : ℕ) (T : Finset ℕ) : Prop extends Moving e j h r T where
  composite : ¬ Nat.Prime ((1+2^r)/3)
  oddAmbient : ∃ b S, Odd b ∧ Forest e b S ∧ T ⊆ S

lemma Moving.same_shift {e j h r g s : ℕ} {T V : Finset ℕ}
    (M : Moving e j h r T) (P : Moving e j g s V) : g = h := by
  rcases lt_trichotomy g h with less|eq|more
  · have a : (2:ℕ)^(g+1) ≤ 2^h := Nat.pow_le_pow_right (by decide) less
    exact False.elim ((not_lt.mpr a) (lt_trans M.shift.1 P.shift.2))
  · exact eq
  · have a : (2:ℕ)^(h+1) ≤ 2^g := Nat.pow_le_pow_right (by decide) more
    exact False.elim ((not_lt.mpr a) (lt_trans P.shift.1 M.shift.2))

lemma CriticalCost.selected {e j : ℕ} (H : CriticalCost e j) :
    ∃ h, ∀ n : ℕ, ∃ r : ℕ, ∃ T : Finset ℕ, n ≤ r ∧ Selected e j h r T := by
  obtain ⟨r,_,F,pr,big,_⟩ := H.non_wagstaff 0
  obtain ⟨h,T,M⟩ := F.moving pr big
  refine ⟨h,fun n => ?_⟩
  obtain ⟨s,ns,G,ps,bs,nw⟩ := H.non_wagstaff n
  obtain ⟨odd,lt,k,U,P,b,S,ob,A,sub⟩ := G
  obtain ⟨g,_,Q⟩ := packet_moving odd lt P ob A sub ps bs
  exact ⟨s,U,ns,M.same_shift Q ▸ Q,nw,b,S,ob,A,sub⟩

lemma Selected.no_large_successor_seed {e j h r N a p : ℕ} {T : Finset ℕ}
    (M : Selected e j h r T) (C : CriticalCut e j N)
    (mp : p ∈ T) (large : N ≤ a) (odd : Odd a) :
    ¬ 1+2^a ∣ 1+p := by
  intro d
  obtain ⟨_,_,Q⟩ := M.quotient
  obtain ⟨V,sub,i,l,le,P⟩ := Q.subtree mp
  have pv := P.source (Q.prime p mp) (Q.big p mp) dvd_rfl
  have A : Packet (1+p) i l (V.erase p) := by
    refine ⟨fun t h => P.prime t (mem_of_mem_erase h),fun t h => P.big t (mem_of_mem_erase h),?_⟩
    apply Nat.eq_of_mul_eq_mul_left (Q.prime p mp).pos
    have f := P.eqn
    rw [← mul_prod_erase V (fun t : ℕ => 1+t) pv,
        ← mul_prod_erase V (fun t : ℕ => t) pv] at f
    convert f using 1
    ring
  obtain ⟨y,eq⟩ := d
  rw [eq] at A
  obtain ⟨U,W,inside,_,_,_,w,c,_,lc,B,_⟩ := A.split
  obtain ⟨b,S,ob,F,s⟩ := M.oddAmbient
  have cost := M.cost
  have fits : Fits e c a := ⟨odd,by omega,w,U,B,b,S,ob,F,
    inside.trans ((erase_subset _ _).trans (sub.trans s))⟩
  have eqc := (C.test a c large (by omega) fits).1
  omega

lemma Selected.embedded {e j h r s p N : ℕ} {T : Finset ℕ}
    (M : Selected e j h r T) (C : CriticalCut e j N)
    (mp : p ∈ T) (large : N ≤ s) (form : 3*p=1+2^s) :
    ∃ V ⊆ T, Moving e j h s V ∧ Packet p (s-h) (j-1) V := by
  obtain ⟨_,_,Q⟩ := M.quotient
  obtain ⟨V,sub,i,l,le,P⟩ := Q.subtree mp
  have R : Packet (1+2^s) i (l+1) V := by
    refine ⟨P.prime,P.big,?_⟩
    rw [←form, mul_assoc,P.eqn,pow_succ]
    ring
  have odd : Odd s := by
    by_contra ho
    obtain ⟨u,eq⟩ := Nat.not_odd_iff_even.mp ho
    have d : 2^s ≡ 1 [MOD 3] := by
      rw [eq,← two_mul,pow_mul]
      simpa using (show (2:ℕ)^2 ≡ 1 [MOD 3] by decide).pow u
    change 2^s % 3 = 1%3 at d
    omega
  obtain ⟨b,S,ob,F,t⟩ := M.oddAmbient
  have cost := M.cost
  have fits : Fits e (l+1) s := ⟨odd,by omega,i,V,R,b,S,ob,F,sub.trans t⟩
  obtain ⟨eq,pr⟩ := C.test s _ large (by omega) fits
  rw [eq] at R
  obtain ⟨g,ig,L⟩ := packet_moving odd cost.2 R ob F (sub.trans t) pr (by have := C.size; omega)
  have same := M.toMoving.same_shift L
  subst g
  rw [ig,show l=j-1 by omega] at P
  exact ⟨V,sub,L,P⟩

#print axioms CriticalCost.selected
#print axioms Selected.no_large_successor_seed
#print axioms Selected.embedded
end UnitaryCore

/-!
# Quantitative gap above an embedded prime

The normalized inverse abundances of two nested moving packets have the
same dyadic shift. Their quotient leaves a deficit strictly below 1/(3p),
and at least 15/(48p) when the outer source has multiple roots.
-/
namespace UnitaryCore
open Finset

lemma Packet.fractional_lower {x k j q : ℕ} {S T : Finset ℕ} (H : Packet x k j S)
    (sub : T ⊆ S) (hq : q ∈ T) : (1:ℚ)/(q+1) ≤ 1-invAb T := by
  have hi : invAb T ≤ ratio q := by
    simpa [invAb] using (Finset.prod_le_prod_of_subset_of_le_one (f := ratio)
      (singleton_subset_iff.mpr hq) (fun p hp => (ratio_pos (H.big p (sub hp))).le)
      (fun _ _ _ => ratio_le _))
  have eq : (1:ℚ)/(q+1) + ratio q = 1 := by
    unfold ratio
    field_simp
    ring
  linarith only [hi,eq]

lemma Selected.index_gap {e j h r s p : ℕ} {T : Finset ℕ}
    (M : Selected e j h r T) (hr : 4 ≤ r)
    (mp : p ∈ T) (form : 3*p=1+2^s) : s+4 ≤ r := by
  have bound := M.toMoving.vertex_ceiling (by omega) M.composite p mp
  rw [form] at bound
  have high := Nat.mul_le_mul_left (1+2^s) (show 8 ≤ 2*r+1 by omega)
  by_contra! no
  have le : (2:ℕ)^r ≤ 2^(s+3) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_add] at le
  norm_num at le
  omega

lemma Moving.normalized_gap {e j h r s p : ℕ} {T V : Finset ℕ}
    (M : Moving e j h r T) (P : Moving e j h s V)
    (sub : V ⊆ T) (form : 3*p=1+2^s) (rs : s+4 ≤ r) :
    (15:ℚ)/16 ≤ (1-invAb (T \ V)) * (3*p) ∧
      (1-invAb (T \ V)) * (3*p) < (1:ℚ) := by
  have c : invAb (T \ V) * invAb V = invAb T := prod_sdiff sub
  rw [P.value,M.value] at c
  have a : invAb (T \ V) * (1+1/(2:ℚ)^s) = 1+1/2^r := by
    apply mul_left_cancel₀ (show (2:ℚ)^h/3^j ≠ 0 by positivity)
    rwa [mul_left_comm]
  have b : 3*(p:ℚ) = 1+2^s := by exact_mod_cast form
  have eq : (1-invAb (T \ V)) * (3*p) = 1 - (2:ℚ)^s/2^r := by
    rw [b]
    field_simp at a ⊢
    linarith only [a]
  rw [eq]
  have high : (2:ℚ)^(s+4) ≤ 2^r := pow_le_pow_right₀ (by norm_num) rs
  rw [pow_add] at high
  have up : (2:ℚ)^s/2^r ≤ 1/16 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [high]
  constructor <;> linarith only [up, (show (0:ℚ)<2^s/2^r by positivity)]

lemma Moving.tail_large {e j h r s p : ℕ} {T V : Finset ℕ}
    (M : Moving e j h r T) (P : Moving e j h s V)
    (sub : V ⊆ T) (form : 3*p=1+2^s) (rs : s+4 ≤ r) :
    (T \ V).Nonempty ∧ ∀ q ∈ T \ V, 3*p < q+1 := by
  obtain ⟨lo,hi⟩ := M.normalized_gap P sub form rs
  constructor
  · by_contra ne
    rw [not_nonempty_iff_eq_empty.mp ne] at lo
    simp [invAb] at lo
    norm_num at lo
  intro q hq
  have le := M.packet.fractional_lower sdiff_subset hq
  have sharp := lt_of_le_of_lt (mul_le_mul_of_nonneg_right le (by positivity : (0:ℚ) ≤ 3*p)) hi
  rw [div_mul_eq_mul_div,one_mul,div_lt_iff₀ (by positivity),one_mul] at sharp
  exact_mod_cast sharp

theorem Selected.no_wagstaff_one {e j h r s p N : ℕ} {T : Finset ℕ}
    (M : Selected e j h r T) (C : CriticalCut e j N) (hr : 4 ≤ r)
    (mp : p ∈ T) (large : N ≤ s) (form : 3*p=1+2^s) (one : p%3=1) : False := by
  obtain ⟨V,sub,P,E⟩ := M.embedded C mp large form
  obtain ⟨ne,big⟩ := M.toMoving.tail_large P sub form (M.index_gap hr mp form)
  obtain ⟨x,hx,Q⟩ := M.quotient
  apply Q.no_singleton_cut (T:=T \ V) (u:=s-h) hx M.prime sdiff_subset ne mp one
  · intro q hq
    have := big q hq
    have := Q.big p mp
    omega
  · rw [Finset.sdiff_sdiff_eq_self sub]
    exact E.eqn

#print axioms Moving.normalized_gap
#print axioms Selected.no_wagstaff_one
end UnitaryCore

/-!
# The first possible parent when p is 2 modulo 3

The exceptional small shifts are 2 and 4. The first would create a
Wagstaff prime 1 modulo 3. The second would give a multiple of seven.
We use the weaker bound 24p on the successor of any such parent.
-/
namespace UnitaryCore
open Finset

lemma Packet.cut_dvd {x k j p u : ℕ} {S V : Finset ℕ}
    (H : Packet x k j S) (P : Packet p u j V)
    (sub : V ⊆ S) (index : u ≤ k) :
    ∀ q ∈ S \ V, 1+q ∣ p * 2^(k-u) * (∏ t ∈ S \ V, t) := by
  have eq : x * (∏ t ∈ S \ V, (1+t)) = p * 2^(k-u) * (∏ t ∈ S \ V, t) := by
    have pos : 0 < 2^u * 3^j * (∏ t ∈ V, t) := Nat.mul_pos (by positivity) P.posprod
    apply Nat.eq_of_mul_eq_mul_left pos
    calc
      _ = p * (x * (∏ t ∈ S, (1+t))) := by
        rw [← P.eqn,← prod_sdiff sub (f := fun t => 1+t)]
        ring
      _ = _ := by
        rw [H.eqn,← prod_sdiff sub (f := fun t => t),
          show (2:ℕ)^k=2^u*2^(k-u) by rw [← pow_add,Nat.add_sub_of_le index]]
        ring
  intro q hq
  rw [←eq]
  exact dvd_mul_of_dvd_right (dvd_prod_of_mem (fun t => 1+t) hq) _

lemma Packet.cut_odd {x k j p u : ℕ} {S V : Finset ℕ}
    (H : Packet x k j S) (P : Packet p u j V) (pp : p.Prime)
    (sub : V ⊆ S) (index : u ≤ k) :
    ∀ q ∈ S \ V, ∀ z : ℕ, z.Prime → z ≠ 2 → z ∣ 1+q → z=p ∨ z ∈ S \ V := by
  intro q hq z pr ne d
  rcases pr.dvd_mul.mp (d.trans (H.cut_dvd P sub index q hq)) with a|b
  · rcases pr.dvd_mul.mp a with c|c
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq pr pp).mp c)
    · exact (ne ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow c))).elim
  · obtain ⟨t,ht,dt⟩ := (pr.prime.dvd_finsetProd_iff (fun n : ℕ => n)).mp b
    exact Or.inr ((Nat.prime_dvd_prime_iff_eq pr (H.prime t (mem_sdiff.mp ht).1)).mp dt ▸ ht)

lemma wagstaff_two_mod_seven {s p : ℕ} (form : 3*p=1+2^s) (two : p%3=2) : p%7=4 := by
  have : (2:ℕ)^s ≡ 2^(s%6) [MOD 63] := by
    conv_lhs => rw [← Nat.mod_add_div s 6, pow_add, pow_mul]
    simpa using ((show (2:ℕ)^6 ≡ 1 [MOD 63] by decide).pow (s/6)).mul_left (2^(s%6))
  change 2^s %63 = 2^(s%6) %63 at this
  have h := Nat.mod_lt s (by decide : 0<6)
  interval_cases z : s%6 <;> norm_num at this <;> omega

lemma Selected.parent_lower {e j h r s p N q : ℕ} {T : Finset ℕ}
    (M : Selected e j h r T) (C : CriticalCut e j N) (hr : 4 ≤ r)
    (mp : p ∈ T) (large : N ≤ s) (form : 3*p=1+2^s) (two : p%3=2)
    (mq : q ∈ T) (dp : p ∣ 1+q) (small : ∀ z : ℕ, z.Prime → z ≠ 2 → z ≤ 11 → ¬ z ∣ 1+q) :
    24*p ≤ 1+q := by
  have pp := M.packet.prime p mp
  have qp := M.packet.prime q mq
  have bp := M.packet.big p mp
  have bq := M.packet.big q mq
  have no3 := small 3 (by decide) (by decide) (by decide)
  have no5 := small 5 (by decide) (by decide) (by decide)
  have no7 := small 7 (by decide) (by decide) (by decide)
  have no11 := small 11 (by decide) (by decide) (by decide)
  have d3 : ¬ 3 ∣ q := fun d => bq.ne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three qp).mp d)
  have qo := Nat.odd_iff.mp (qp.odd_of_ne_two (by omega))
  have c := Nat.coprime_two_left.mpr (pp.odd_of_ne_two (by omega))
  have dv := c.mul_dvd_of_dvd_of_dvd (by omega : 2 ∣ 1+q) dp
  have no4 : 1+q ≠ 4*p := by
    intro d
    have frm : 3*q=1+2^(s+2) := by
      rw [pow_add, show (2:ℕ)^2=4 by decide]
      omega
    exact M.no_wagstaff_one C hr mq (by omega : N ≤ s+2) frm (by omega)
  have no16 : 1+q ≠ 16*p := by
    intro d
    have seven := wagstaff_two_mod_seven form two
    have div : 7 ∣ q := by omega
    have q7 := (Nat.prime_dvd_prime_iff_eq (by decide) qp).mp div
    omega
  obtain ⟨k,ek⟩ := dv
  by_contra! fail
  have bound : k < 12 := by
    by_contra! big
    have := Nat.mul_le_mul_left (2*p) big
    omega
  interval_cases k <;> norm_num at ek <;> omega

#print axioms Selected.parent_lower
end UnitaryCore

/-!
# Exclusion of every sufficiently large Wagstaff prime in a minimal packet

This complements the residue-one singleton obstruction with a special
residue-two argument for a Wagstaff vertex itself. The quoted endpoint
lemmas below reproduce the private finite-subset argument from our
earlier DivisorCost.lean. They require no new hypotheses.
-/
namespace UnitaryCore
open Finset
private lemma Packet.interior_endpoint_prod {x k j : ℕ} {S T : Finset ℕ} (H : Packet x k j T)
    (subT : S ⊆ T) :
    (∏ p ∈ tips S, endpoint p) ≤ invAb S := by
  classical
  let N := S \ tips S
  have ns : N ⊆ S := Finset.sdiff_subset
  have ts : tips S ⊆ S := Finset.filter_subset _ _
  have child : ∀ q ∈ N, ∃ p, p ∈ S ∧ p ∣ 1+q := by
    intro q hq
    have ne : (kids S q).card ≠ 0 := fun he =>
      (mem_sdiff.mp hq).2 (mem_filter.mpr ⟨ns hq,he⟩)
    obtain ⟨p,hp⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero ne)
    exact ⟨p,mem_filter.mp hp⟩
  choose! f hf using child
  have fi : Set.InjOn f ↑N := by
    intro q hq r hr e
    have d := (hf q hq).2
    rw [e] at d
    exact H.one_parent (subT (hf r hr).1) (subT (ns hq)) (subT (ns hr)) d (hf r hr).2
  have sub : N.image f ⊆ S := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    exact (hf q hq).1
  have main : (∏ p ∈ S, weight p) ≤ ∏ q ∈ N, endpoint q := by
    apply le_trans (Finset.prod_le_prod_of_subset_of_le_one sub
      (fun p hp => (weight_pos (H.big p (subT hp))).le) (fun p hp _ => weight_le (H.big p (subT hp))))
    rw [Finset.prod_image fi]
    exact Finset.prod_le_prod (fun q hq => (weight_pos (H.big _ (subT (hf q hq).1))).le)
      (fun q hq => H.edge_weight (subT (hf q hq).1) (subT (ns hq)) (hf q hq).2)
  have pos : (0:ℚ) < ∏ p ∈ S, weight p :=
    Finset.prod_pos (fun p hp => weight_pos (H.big p (subT hp)))
  apply le_of_mul_le_mul_left _ pos
  calc
    _ ≤ (∏ q ∈ N, endpoint q) * ∏ p ∈ tips S, endpoint p := by
      apply mul_le_mul_of_nonneg_right main
      apply Finset.prod_nonneg
      intro p hp
      have b := H.big p (subT (ts hp))
      rw [endpoint_eq b]
      exact mul_nonneg (weight_pos b).le (ratio_pos b).le
    _ = ∏ p ∈ S, endpoint p := Finset.prod_sdiff ts
    _ = _ := by
      unfold invAb
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl (fun p hp => endpoint_eq (H.big p (subT hp)))

private lemma Packet.interior_endpoint_sum {x k j : ℕ} {S T : Finset ℕ} (H : Packet x k j T)
    (subT : S ⊆ T) :
    1 - (∑ p ∈ tips S, (2:ℚ)/((p:ℚ)+1)) ≤ invAb S := by
  apply le_trans _ (H.interior_endpoint_prod subT)
  apply product_union (fun p : ℕ => (2:ℚ)/(p+1)) (fun p _ => by positivity)
  intro p hp
  have h : (3:ℚ) < p := by exact_mod_cast H.big p (subT (mem_filter.mp hp).1)
  exact (div_le_iff₀ (by positivity)).mpr (by linarith)

lemma Selected.interior_bound {e j h r s p N : ℕ} {T V : Finset ℕ}
    (M : Selected e j h r T) (C : CriticalCut e j N) (hr : 4 ≤ r)
    (mp : p ∈ T) (large : N ≤ s) (form : 3*p=1+2^s) (two : p%3=2)
    (sub : V ⊆ T) (P : Moving e j h s V) (E : Packet p (s-h) (j-1) V) :
    1-invAb (T \ V) ≤ 1/(12*(p:ℚ)) + 8/(3*2^(s+2)) := by
  classical
  have rs := M.index_gap hr mp form
  have high := (M.toMoving.tail_large P sub form rs).2
  obtain ⟨x,_,Q⟩ := M.quotient
  have pp := Q.prime p mp
  have bp := Q.big p mp
  have out := Q.cut_odd E pp sub (by omega)
  let R := T \ V
  let D := (tips R).filter (fun q => p ∣ 1+q)
  let F := tips R \ D
  have dp : D ⊆ tips R := filter_subset _ _
  have tp : tips R ⊆ R := filter_subset _ _
  have rt : R ⊆ T := Finset.sdiff_subset
  have ee (q) (hq : q ∈ D) : p ∣ 1+q := (mem_filter.mp hq).2
  have small (q) (mq : q ∈ R) (z) (pr : Nat.Prime z) (nz : z ≠ 2)
      (le : z ≤ 11) : ¬ z ∣ 1+q := by
    intro dvd
    rcases out q mq z pr nz dvd with eq | mem
    · have big : 64 ≤ (2:ℕ)^s := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
        (show 6 ≤ s by have := C.size; omega)
      omega
    · have := high z mem
      omega
  have edge : (∑ q ∈ D, (2:ℚ)/((q:ℚ)+1)) ≤ 1/(12*(p:ℚ)) := by
    by_cases ne : D.Nonempty
    · obtain ⟨q,hq⟩ := ne
      have qm := tp (dp hq)
      have eq : D = {q} := by
        apply eq_singleton_iff_unique_mem.mpr
        exact ⟨hq,fun z hz => Q.one_parent mp (rt (tp (dp hz))) (rt qm) (ee _ hz) (ee _ hq)⟩
      rw [eq,sum_singleton]
      have g := M.parent_lower C hr mp large form two (rt qm) (ee q hq) (small q qm)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have g' : 24*(p:ℚ) ≤ 1+q := by exact_mod_cast g
      linarith only [g']
    · rw [not_nonempty_iff_eq_empty.mp ne,sum_empty]
      positivity
  have pure (q) (hq : q ∈ F) : ∃ u : ℕ, Odd u ∧ s+2 ≤ u ∧ 1+q = 2^u := by
    obtain ⟨ht,notD⟩ := mem_sdiff.mp hq
    have qm := tp ht
    have q3 := Q.big q (rt qm)
    have power : ordCompl[2] (1+q) = 1 := by
      by_contra ne
      obtain ⟨z,pr,d⟩ := Nat.exists_prime_and_dvd ne
      have dq := d.trans (Nat.ordCompl_dvd (1+q) 2)
      have n2 : z ≠ 2 := by
        rintro rfl
        exact Nat.not_dvd_ordCompl (n := 1+q) (by decide) (by omega) d
      rcases out q qm z pr n2 dq with e|zr
      · exact notD (mem_filter.mpr ⟨ht,e ▸ dq⟩)
      · have hin : z ∈ kids R q := mem_filter.mpr ⟨zr,dq⟩
        rw [card_eq_zero.mp (mem_filter.mp ht).2] at hin
        simp at hin
    let u := (1+q).factorization 2
    have eq : 2^u = 1+q := by
      simpa only [power, Nat.mul_one] using Nat.ordProj_mul_ordCompl_eq_self (1+q) 2
    have pm : u.Prime := by
      have ne : q = mersenne u := by unfold mersenne; omega
      exact Nat.Prime.of_mersenne (ne ▸ Q.prime q (rt qm))
    have un : s < u := by
      have := high q qm
      exact (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp (by omega)
    have odd := pm.odd_of_ne_two (by have := C.size; omega)
    have := Nat.odd_iff.mp odd
    have os := Nat.odd_iff.mp P.odd
    exact ⟨u,odd,by omega,eq.symm⟩
  have tt := quarter_tail F (2^(s+2)) (by positivity) (by
    intro q hq
    obtain ⟨u,_,lo,eq⟩ := pure q hq
    rw [eq]
    exact Nat.pow_le_pow_right (by decide) lo) (by
    intro q hq z hz qz
    obtain ⟨u,ou,_,eu⟩ := pure q hq
    obtain ⟨v,ov,_,ev⟩ := pure z hz
    have uv : u<v := by
      by_contra! vu
      have := Nat.pow_le_pow_right (by decide : 0<2) vu
      omega
    have := Nat.odd_iff.mp ou
    have vv := Nat.odd_iff.mp ov
    rw [eu,ev,show (4:ℕ)*2^u = 2^(u+2) by ring]
    exact Nat.pow_le_pow_right (by decide) (by omega))
  push_cast at tt
  have tot := Q.interior_endpoint_sum rt
  rw [← sum_sdiff dp] at tot
  change 1 - ((∑ q ∈ F, (2:ℚ)/((q:ℚ)+1)) + _) ≤ invAb (T \ V) at tot
  linarith only [edge,tt,tot]

theorem Selected.no_large_wagstaff {e j h r s p N : ℕ} {T : Finset ℕ}
    (M : Selected e j h r T) (C : CriticalCut e j N) (hr : 4 ≤ r)
    (mp : p ∈ T) (large : N ≤ s) : 3*p ≠ 1+2^s := by
  intro form
  have pp := M.packet.prime p mp
  have bp := M.packet.big p mp
  have no3 : ¬ 3 ∣ p := fun d => bp.ne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp d)
  have no1 : p%3 ≠ 1 := M.no_wagstaff_one C hr mp large form
  have two : p%3 = 2 := by omega
  obtain ⟨V,sub,P,E⟩ := M.embedded C mp large form
  have lo := (M.toMoving.normalized_gap P sub form (M.index_gap hr mp form)).1
  have hi := M.interior_bound C hr mp large form two sub P E
  have le : (64:ℚ) ≤ 2^s := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2)
    (show 6 ≤ s by have := C.size; omega)
  have b : 3*(p:ℚ) = 1+2^s := by exact_mod_cast form
  have w := mul_le_mul_of_nonneg_right lo (by positivity : (0:ℚ) ≤ 2^s)
  rw [pow_add] at hi
  field_simp at hi
  linarith only [w,hi,le,b]

theorem failure_selected (fail : ¬ H3) :
    ∃ e j h N, Eligible e ∧ CriticalCost e j ∧ CriticalCut e j N ∧
      ∀ n : ℕ, ∃ r : ℕ, ∃ T : Finset ℕ, n ≤ r ∧ Selected e j h r T ∧
        (∀ p ∈ T, ∀ s ≥ N, 3*p ≠ 1+2^s) ∧
        (∀ p ∈ T, ∀ a ≥ N, Odd a → ¬ 1+2^a ∣ 1+p) := by
  obtain ⟨e,j,_,E,H,_⟩ := failure_many_composite fail
  obtain ⟨N,C⟩ := H.cut
  obtain ⟨h,all⟩ := H.selected
  refine ⟨e,j,h,N,E,H,C,fun n => ?_⟩
  obtain ⟨r,T,large,M⟩ := all (n+4)
  exact ⟨r,T,by omega,M,fun _ mp _ big => M.no_large_wagstaff C (by omega) mp big,
    fun _ mp _ big odd => M.no_large_successor_seed C mp big odd⟩

#print axioms Selected.no_large_wagstaff
#print axioms failure_selected
end UnitaryCore
