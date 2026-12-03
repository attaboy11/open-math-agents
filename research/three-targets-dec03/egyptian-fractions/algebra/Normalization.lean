import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic

namespace EgyptianCertificates

def AtCost (p m : ℕ) : Prop :=
  ∃ c d : ℕ, 0 < c ∧ 0 < d ∧ c ^ 2 * d = m ∧
    ((∃ a : ℕ, 0 < a ∧ 4*a*c*d - 1 ∣ c*p+a) ∨
     ∃ k s : ℕ, k*s = 4*c^2*d+1 ∧ 4*c*d ∣ p+s)

/-- Absorb the square part of d while preserving certificate cost. -/
theorem squarefree_normalization (p m : ℕ) : AtCost p m ↔
    ∃ c d : ℕ, 0 < c ∧ 0 < d ∧ Squarefree d ∧ c^2*d=m ∧
      ((∃ a : ℕ, 0<a ∧ 4*a*c*d-1 ∣ c*p+a) ∨
       ∃ k s : ℕ, k*s=4*c^2*d+1 ∧ 4*c*d ∣ p+s) := by
  constructor
  · rintro ⟨c,d,hc,hd,hm,hw⟩
    obtain ⟨e,r,he,hr,rfl,hfree⟩ := Nat.sq_mul_squarefree_of_pos hd
    have hcost : (c*r)^2*e = c^2*(r^2*e) := by ring
    refine ⟨c*r,e,Nat.mul_pos hc hr,he,hfree,hcost.trans hm,?_⟩
    rcases hw with ⟨a,ha,b,hb⟩ | ⟨k,s,hks,t,ht⟩
    · left
      refine ⟨a*r,Nat.mul_pos ha hr,b*r,?_⟩
      have heq : 4*(a*r)*(c*r)*e = 4*a*c*(r^2*e) := by ring
      rw [heq]
      calc
        c*r*p+a*r = (c*p+a)*r := by ring
        _ = _ := by rw [hb]; ring
    · right
      refine ⟨k,s,?_,t*r,?_⟩
      · convert hks using 1; ring
      · rw [ht]; ring
  · rintro ⟨c,d,hc,hd,_,hm,hw⟩
    exact ⟨c,d,hc,hd,hm,hw⟩

/-- Symmetric factor-pair test for the first alternative. -/
theorem first_iff_factors (p c d : ℕ) (hc : 0 < c) (hd : 0 < d) :
    (∃ a : ℕ, 0<a ∧ 4*a*c*d-1 ∣ c*p+a) ↔
      ∃ u v : ℕ, u*v=4*c^2*d*p+1 ∧ 4*c*d ∣ u+1 ∧ 4*c*d ∣ v+1 := by
  let D := 4*c*d
  have hD : 0 < D := by dsimp [D]; positivity
  have hscale (a : ℕ) : 4*a*c*d = D*a := by dsimp [D]; ring
  have hM : 4*c^2*d*p = D*(c*p) := by dsimp [D]; ring
  simp_rw [hscale]
  rw [hM]
  change _ ↔ ∃ u v : ℕ, u*v = D*(c*p)+1 ∧ D ∣ u+1 ∧ D ∣ v+1
  constructor
  · rintro ⟨a,ha,b,hb⟩
    have hbpos : 0 < b := by
      by_contra! h
      have : b=0 := by omega
      simp [this] at hb
      omega
    have hA : 1 ≤ D*a := Nat.mul_pos hD ha
    have hB : 1 ≤ D*b := Nat.mul_pos hD hbpos
    let u := D*a-1
    let v := D*b-1
    have hu : u+1 = D*a := Nat.sub_add_cancel hA
    have hv : v+1 = D*b := Nat.sub_add_cancel hB
    change c*p+a = u*b at hb
    refine ⟨u,v,?_,⟨a,hu⟩,⟨b,hv⟩⟩
    have h := congrArg (fun x : ℕ => D*x) hb
    have h' := congrArg (fun x : ℕ => u*x) hv
    nlinarith only [h,h',hu]
  · rintro ⟨u,v,huv,⟨a,ha⟩,⟨b,hb⟩⟩
    have ha0 : 0 < a := by
      by_contra! h
      have : a=0 := by omega
      simp [this] at ha
    refine ⟨a,ha0,b,?_⟩
    have hu : D*a-1=u := by omega
    rw [hu]
    apply Nat.eq_of_mul_eq_mul_left hD
    have h' := congrArg (fun x : ℕ => u*x) hb
    nlinarith only [huv,ha,h']

/-- Only one factor needs the congruence test. The complementary factor inherits it. -/
theorem first_iff_one_factor (p c d : ℕ) (hc : 0<c) (hd : 0<d) :
    (∃ a : ℕ, 0<a ∧ 4*a*c*d-1 ∣ c*p+a) ↔
      ∃ u : ℕ, u ∣ 4*c^2*d*p+1 ∧ 4*c*d ∣ u+1 := by
  rw [first_iff_factors p c d hc hd]
  constructor
  · rintro ⟨u,v,huv,hu,_⟩
    exact ⟨u,⟨v,huv.symm⟩,hu⟩
  · rintro ⟨u,⟨v,h⟩,hu⟩
    refine ⟨u,v,h.symm,hu,?_⟩
    have hmul : 4*c*d ∣ (u+1)*v := dvd_mul_of_dvd_left hu v
    have hid : (u+1)*v = 4*c*d*(c*p)+(v+1) := by
      rw [add_mul, one_mul, ← h]; ring
    rw [hid] at hmul
    exact (Nat.dvd_add_right (Nat.dvd_mul_right (4*c*d) (c*p))).mp hmul

end EgyptianCertificates

#print axioms EgyptianCertificates.squarefree_normalization
#print axioms EgyptianCertificates.first_iff_factors

#print axioms EgyptianCertificates.first_iff_one_factor
