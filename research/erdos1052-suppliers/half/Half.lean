import Affine
namespace UnitaryCore

/-- A local cut. M divides the source minus one and the vertex plus one. -/
lemma AffinePath.cut {M L p c : ℕ} (h : AffinePath (1+M*L) p)
    (dv : 1+p = M*c) :
    ∃ A D : ℕ, 0 < D ∧ D ≤ A ∧
      (A % 2 = 1 → D = A) ∧ (D = 2 → ∃ b : ℕ, A = 2^b) ∧
      M*L + 2*A+1 = M*(A*c)+D ∧ M ≤ 2*A+1-D ∧ L < A*c := by
  obtain ⟨A,D,pos,da,eq,odd,two⟩ := h
  have e : M*L + 2*A+1 = M*(A*c)+D := by
    rw [show M*(A*c) = A*(1+p) by rw [dv]; ring,mul_add,mul_one]
    omega
  have low : L < A*c := by
    by_contra! bad
    have := Nat.mul_le_mul_left M bad
    omega
  have u := Nat.mul_le_mul_left M (show L+1 ≤ A*c from low)
  rw [mul_add,mul_one] at u
  exact ⟨A,D,pos,da,odd,two,e,by omega,low⟩

/-- No binary successor carries the upper half of the binary exponent. -/
lemma binary_cut {N p : ℕ} (n : 4 ≤ N) (evenN : Even N) (h : AffinePath (1+2*N*N) p)
    (d : 2*N ∣ 1+p) : False := by
  obtain ⟨c,eq⟩ := d
  obtain ⟨A,D,pos,da,odd,_,bal,lo,lt⟩ := h.cut eq
  have cp : 0 < c := Nat.pos_of_mul_pos_left (show 0 < 2*N*c by omega)
  have ge : N ≤ A := by omega
  have top : A*c ≤ N+1 := by
    by_contra! big
    have ac : A ≤ A*c := by simpa using Nat.mul_le_mul_left A (show 1 ≤ c from cp)
    have := Nat.mul_le_mul_left (2*N-2) (show N+2 ≤ A*c from big)
    rw [Nat.sub_mul,Nat.sub_mul] at this
    have l := Nat.mul_le_mul_right (N+2) (show 2 ≤ 2*N by omega)
    have r := Nat.mul_le_mul_right (A*c) (show 2 ≤ 2*N by omega)
    rw [Nat.sub_le_iff_le_add] at this
    have e : 2*N*(N+2) = 2*N*N+4*N := by ring
    omega
  have ca : c = 1 := by
    by_contra ne
    have := Nat.mul_le_mul_left A (show 2 ≤ c by omega)
    omega
  subst c
  rw [mul_one] at lt top bal
  have a : A = N+1 := by omega
  have d3 : D = 3 := by rw [a] at bal; nlinarith
  have ev : Even N → False := by
    intro en
    have := Nat.even_iff.mp en
    have := odd (by omega)
    omega
  exact ev evenN

/-- An exact even ternary source cannot contain a successor divisible
by the square root of its power of three. -/
lemma ternary_cut {M p : ℕ} (m : 9 ≤ M) (no8 : ¬ 8 ∣ M+1)
    (h : AffinePath (1+M*M) p) (d : 2*M ∣ 1+p) : False := by
  obtain ⟨c,eq⟩ := d
  have eq2 : 1+p = M*(2*c) := by rw [eq]; ring
  obtain ⟨A,D,pos,da,_,two,bal,lo,lt⟩ := h.cut eq2
  have cp : 0 < c := Nat.pos_of_mul_pos_left (show 0 < 2*M*c by omega)
  have ac : 2*A ≤ A*(2*c) := by nlinarith [Nat.mul_le_mul_left A (show 1 ≤ c from cp)]
  have top : A*(2*c) ≤ M+1 := by
    by_contra! big
    have aux : (M-1)*(M+2) ≤ (M-1)*(A*(2*c)) :=
      Nat.mul_le_mul_left _ (show M+2 ≤ A*(2*c) from big)
    have e : (M-1)*(M+2)+2 = M*M+M := by
      have t : M = M-1+1 := by omega
      conv => rhs; rw [t]
      nlinarith
    have r : (M-1)*(A*(2*c)) + A*(2*c) = M*(A*(2*c)) := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
    omega
  have a : A*(2*c) = M+1 := by omega
  rw [a,mul_add,mul_one] at bal
  have ca : c = 1 := by
    by_contra ne
    have := Nat.mul_le_mul_left A (show 4 ≤ 2*c by omega)
    omega
  subst c
  rw [mul_one] at a
  have d2 : D = 2 := by
    have ev : M % 2 = 1 := by omega
    omega
  obtain ⟨b,bp⟩ := two d2
  have lb : 2 ≤ b := by
    by_contra! small
    interval_cases b <;> norm_num at bp <;> omega
  apply no8
  rw [← a,bp,← pow_succ]
  exact pow_dvd_pow 2 (show 3 ≤ b+1 by omega)

lemma no_eight_pow_three (m : ℕ) : ¬ 8 ∣ 3^m+1 := by
  have mod8 : (3:ℕ)^m % 8 = 1 ∨ (3:ℕ)^m % 8 = 3 := by
    induction m with
    | zero => decide
    | succ m ih =>
      rw [pow_succ,Nat.mul_mod]
      rcases ih with h|h <;> rw [h] <;> decide
  omega

open Finset
variable {S : Finset ℕ} {k j p m : ℕ}

theorem Packet.binary_half (H : Packet (1+2^(2*m+1)) k j S)
    (big : 2 ≤ m) (mem : p ∈ S) : ¬ 2^(m+1) ∣ 1+p := by
  have aff := H.affine p mem
  rw [show (2:ℕ)^(2*m+1) = 2*2^m*2^m by rw [pow_succ,two_mul,pow_add]; ring] at aff
  rw [pow_succ,mul_comm]
  have evenN : Even ((2:ℕ)^m) := Even.pow_of_ne_zero (by decide) (by omega)
  exact binary_cut (Nat.pow_le_pow_right (show 0 < (2:ℕ) by decide) big) evenN aff

theorem Packet.ternary_half (H : Packet (1+3^(2*m)) k j S)
    (big : 2 ≤ m) (mem : p ∈ S) : ¬ 3^m ∣ 1+p := by
  have aff := H.affine p mem
  rw [two_mul,pow_add] at aff
  intro d
  have two : 2 ∣ 1+p := by
    obtain ⟨u,h⟩ := (H.prime p mem).odd_of_ne_two (by have := H.big p mem; omega)
    exact ⟨u+1,by omega⟩
  have cp : Nat.Coprime 2 (3^m) := (show Nat.Coprime 2 3 by decide).pow_right _
  exact ternary_cut (Nat.pow_le_pow_right (show 0 < (3:ℕ) by decide) big) (no_eight_pow_three m) aff
    (cp.mul_dvd_of_dvd_of_dvd two d)

theorem Forest.simultaneous_half {n : ℕ}
    (H : Forest (2*m) (2*n+1) S) (em : 2 ≤ m) (an : 2 ≤ n) :
    ∃ T U : Finset ℕ, Disjoint T U ∧ T ∪ U = S ∧
      (∀ q ∈ T, ¬ 2^(n+1) ∣ 1+q) ∧
      (∀ q ∈ U, ¬ 3^m ∣ 1+q) := by
  obtain ⟨T,U,_,_,dis,un,_,_,_,_,b,t⟩ := H.whole.split
  exact ⟨T,U,dis,un,fun _ => b.binary_half an,fun _ => t.ternary_half em⟩

#print axioms Packet.binary_half
#print axioms Packet.ternary_half
#print axioms Forest.simultaneous_half
end UnitaryCore
