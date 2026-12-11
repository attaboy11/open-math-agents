import Full

/-!
# Limits on individual successors in Erdős 1052

For AaronChapman's H3 of #219757. The affine argument traces a path
from a prime to its source. The value at one detects equality, including
the possible pure doubling path. The terminal calculation for a large
power of three is motivated by A. Rodionov's four-supplier argument.
-/

namespace UnitaryCore
open Finset

def AffinePath (x p : ℕ) : Prop :=
  ∃ A D : ℕ, 0 < D ∧ D ≤ A ∧ x + A = A*p + D ∧
    (A % 2 = 1 → D = A) ∧
    (D = 2 → ∃ b : ℕ, A = 2^b)

lemma AffinePath.step {x p q : ℕ} (h : AffinePath x q)
    (pr : p.Prime) (big : 3 < p) (qr : q.Prime) (qbig : 3 < q)
    (dvd : p ∣ 1+q) : AffinePath x p ∧ p < q := by
  obtain ⟨A,D,pos,da,eq,_,two⟩ := h
  obtain ⟨d,hd⟩ := dvd
  have q2 := qr.odd_of_ne_two (by omega)
  have p2 := pr.odd_of_ne_two (by omega)
  have ed : Even d := by
    have e : Even (p*d) := by rw [← hd]; obtain ⟨k,hk⟩ := q2; exact ⟨k+1,by omega⟩
    exact (Nat.even_mul.mp e).resolve_left (Nat.not_even_iff_odd.mpr p2)
  have e2 := Nat.even_iff.mp ed
  have dp : 0 < d := Nat.pos_of_mul_pos_left (show 0 < p*d by omega)
  have d2 : 2 ≤ d := by omega
  have grow := Nat.mul_le_mul_left p d2
  refine ⟨?_,by omega⟩
  have sq := Nat.mul_le_mul_left A d2
  refine ⟨A*d,A*d-2*A+D,by omega,by omega,?_,?_,?_⟩
  · have E : A*d*p = A*(1+q) := by rw [hd]; ring
    rw [E,mul_add,mul_one]
    omega
  · have := Nat.even_iff.mp (Nat.even_mul.mpr (Or.inr ed) : Even (A*d))
    omega
  · intro delta
    have d2' : d = 2 := by
      by_contra ne
      have := Nat.mul_le_mul_left A (show 4 ≤ d by omega)
      omega
    subst d
    obtain ⟨b,hb⟩ := two (by omega)
    exact ⟨b+1,by rw [hb,pow_succ]⟩

theorem Packet.affine {x k j : ℕ} {S : Finset ℕ} (H : Packet x k j S)
    (p : ℕ) (hp : p ∈ S) : AffinePath x p := by
  classical
  by_contra fail
  let badSet := S.filter (fun v => ¬AffinePath x v)
  obtain ⟨v,hv,maxv⟩ := exists_max_image badSet id ⟨p,mem_filter.mpr ⟨hp,fail⟩⟩
  obtain ⟨mv,fv⟩ := mem_filter.mp hv
  have pr := H.prime v mv
  have d : v ∣ x * (∏ q ∈ S, (1+q)) := by
    rw [H.eqn]
    exact dvd_mul_of_dvd_right (dvd_prod_of_mem (fun z : ℕ => z) mv) _
  rcases pr.dvd_mul.mp d with root|up
  · obtain ⟨A,rfl⟩ := root
    have pos := H.positive
    exact fv ⟨A,A,Nat.pos_of_mul_pos_left pos,le_rfl,by ring,fun _ => rfl,
      fun a => ⟨1,by simpa using a⟩⟩
  · obtain ⟨q,mq,dq⟩ := (pr.prime.dvd_finsetProd_iff (fun z : ℕ => 1+z)).mp up
    have vq : v < q := by
      have u := Nat.le_of_dvd (by omega) dq
      have q2 := (H.prime q mq).odd_of_ne_two (by have := H.big q mq; omega)
      have v2 := pr.odd_of_ne_two (by have := H.big v mv; omega)
      obtain ⟨j,hj⟩ := q2
      obtain ⟨i,hi⟩ := v2
      by_cases h : v=q
      · rw [← h] at dq
        have unit : v ∣ 1 := (Nat.dvd_add_left (dvd_refl v)).mp dq
        have := H.big v mv
        have := Nat.le_of_dvd (by decide) unit
        omega
      omega
    have aq : AffinePath x q := by
      by_contra nq
      exact vq.not_ge (maxv q (mem_filter.mpr ⟨mq,nq⟩))
    exact fv (aq.step pr (H.big v mv) (H.prime q mq) (H.big q mq) dq).1

#print axioms Packet.affine
end UnitaryCore
