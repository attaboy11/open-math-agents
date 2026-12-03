/- Independently verified minimum certificate cost for p = 363652249.
The source imports the factor-pair equivalence proved in Normalization.lean.
It checks both Egyptian fraction certificate alternatives and every input
hypothesis of Erdős 242's registered residual case for this one prime. -/
import Normalization

namespace EgyptianCertificates.Record
def p : ℕ := 363652249

/-- Check possible smaller members of a factor pair in the required residue class. -/
def noFactor (N D : ℕ) : Bool :=
  (List.range ((N.sqrt+1)/D + 1)).all fun a =>
    decide (¬ (D*a-1) ∣ N)

private theorem noFactor_sound {N D u v : ℕ} (hD : 0 < D)
    (huv : u*v=N) (hu : D ∣ u+1) (hv : D ∣ v+1) (hh : noFactor N D = true) : False := by
  have smaller (x y : ℕ) (hn : x*y=N) (hl : x≤y) (hx : D ∣ x+1) : False := by
    obtain ⟨a,ha⟩ := hx
    have hsq : x ≤ N.sqrt := Nat.le_sqrt.mpr (hn ▸ Nat.mul_le_mul_left x hl)
    have hr : a ≤ (N.sqrt+1)/D := (Nat.le_div_iff_mul_le hD).mpr (by rw [Nat.mul_comm,←ha]; omega)
    have ht := (List.all_eq_true.mp hh) a (List.mem_range.mpr (by omega))
    have had : D*a-1=x := by omega
    exact (of_decide_eq_true ht) (had ▸ ⟨y,hn.symm⟩)
  rcases le_total u v with h | h
  · exact smaller u v huv h hu
  · exact smaller v u ((Nat.mul_comm v u).trans huv) h hv

/-- The second alternative has a divisor s of 4m+1, so test through 4m+1. -/
def noSecond (p m D : ℕ) : Bool :=
  (List.range (4*m+2)).all fun s => decide (¬ s ∣ 4*m+1 ∨ ¬ D ∣ p+s)

def ruledOut (p c d : ℕ) : Bool :=
  noFactor (4*c^2*d*p+1) (4*c*d) && noSecond p (c^2*d) (4*c*d)

theorem ruledOut_sound {p c d : ℕ} (hc : 0<c) (hd : 0<d)
    (hh : ruledOut p c d = true) :
    ¬ ((∃ a : ℕ, 0 < a ∧ 4*a*c*d-1 ∣ c*p+a) ∨
       ∃ k s : ℕ, k*s=4*c^2*d+1 ∧ 4*c*d ∣ p+s) := by
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp hh
  rintro (h | ⟨k,s,hks,ht⟩)
  · obtain ⟨u,v,huv,hu,hv⟩ := (first_iff_factors p c d hc hd).mp h
    exact noFactor_sound (by positivity) huv hu hv h₁
  · have hs : s ∣ 4*(c^2*d)+1 := ⟨k, by simpa [mul_assoc,mul_comm,mul_left_comm] using hks.symm⟩
    have hsb := Nat.le_of_dvd (by positivity) hs
    have hin : s ∈ List.range (4*(c^2*d)+2) := List.mem_range.mpr (by omega)
    exact (of_decide_eq_true ((List.all_eq_true.mp h₂) s hin)).elim (· hs) (· ht)

theorem attained : AtCost p 54 := by
  refine ⟨3,6,by decide,by decide,by decide,Or.inl ⟨1,by decide,?_⟩⟩
  decide

end EgyptianCertificates.Record
namespace EgyptianCertificates.Record
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_1_1 : ruledOut p 1 1 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_1_2 : ruledOut p 1 2 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_1_3 : ruledOut p 1 3 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_1_4 : ruledOut p 1 4 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_1_5 : ruledOut p 1 5 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_1_6 : ruledOut p 1 6 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_1_7 : ruledOut p 1 7 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_1_8 : ruledOut p 1 8 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_1_9 : ruledOut p 1 9 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_1_10 : ruledOut p 1 10 = true := by decide +kernel
end EgyptianCertificates.Record
namespace EgyptianCertificates.Record
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_1_11 : ruledOut p 1 11 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_1_12 : ruledOut p 1 12 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_1_13 : ruledOut p 1 13 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_1_14 : ruledOut p 1 14 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_1_15 : ruledOut p 1 15 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_1_16 : ruledOut p 1 16 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_1_17 : ruledOut p 1 17 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_1_18 : ruledOut p 1 18 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_1_19 : ruledOut p 1 19 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_1_20 : ruledOut p 1 20 = true := by decide +kernel
end EgyptianCertificates.Record
namespace EgyptianCertificates.Record
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_1_21 : ruledOut p 1 21 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_1_22 : ruledOut p 1 22 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_1_23 : ruledOut p 1 23 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_1_24 : ruledOut p 1 24 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_1_25 : ruledOut p 1 25 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_1_26 : ruledOut p 1 26 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_1_27 : ruledOut p 1 27 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_1_28 : ruledOut p 1 28 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_1_29 : ruledOut p 1 29 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_1_30 : ruledOut p 1 30 = true := by decide +kernel
end EgyptianCertificates.Record
namespace EgyptianCertificates.Record
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_1_31 : ruledOut p 1 31 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_1_32 : ruledOut p 1 32 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_1_33 : ruledOut p 1 33 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_1_34 : ruledOut p 1 34 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_1_35 : ruledOut p 1 35 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_1_36 : ruledOut p 1 36 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_1_37 : ruledOut p 1 37 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_1_38 : ruledOut p 1 38 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_1_39 : ruledOut p 1 39 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_1_40 : ruledOut p 1 40 = true := by decide +kernel
end EgyptianCertificates.Record
namespace EgyptianCertificates.Record
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_1_41 : ruledOut p 1 41 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_1_42 : ruledOut p 1 42 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_1_43 : ruledOut p 1 43 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_1_44 : ruledOut p 1 44 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_1_45 : ruledOut p 1 45 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_1_46 : ruledOut p 1 46 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_1_47 : ruledOut p 1 47 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_1_48 : ruledOut p 1 48 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_1_49 : ruledOut p 1 49 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_1_50 : ruledOut p 1 50 = true := by decide +kernel
end EgyptianCertificates.Record
namespace EgyptianCertificates.Record
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_1_51 : ruledOut p 1 51 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_1_52 : ruledOut p 1 52 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_1_53 : ruledOut p 1 53 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_2_1 : ruledOut p 2 1 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_2_2 : ruledOut p 2 2 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_2_3 : ruledOut p 2 3 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_2_4 : ruledOut p 2 4 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_2_5 : ruledOut p 2 5 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_2_6 : ruledOut p 2 6 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_2_7 : ruledOut p 2 7 = true := by decide +kernel
end EgyptianCertificates.Record
namespace EgyptianCertificates.Record
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_2_8 : ruledOut p 2 8 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_2_9 : ruledOut p 2 9 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_2_10 : ruledOut p 2 10 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_2_11 : ruledOut p 2 11 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_2_12 : ruledOut p 2 12 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_2_13 : ruledOut p 2 13 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_3_1 : ruledOut p 3 1 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_3_2 : ruledOut p 3 2 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_3_3 : ruledOut p 3 3 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_3_4 : ruledOut p 3 4 = true := by decide +kernel
end EgyptianCertificates.Record
namespace EgyptianCertificates.Record
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_3_5 : ruledOut p 3 5 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_4_1 : ruledOut p 4 1 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_4_2 : ruledOut p 4 2 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_4_3 : ruledOut p 4 3 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_5_1 : ruledOut p 5 1 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_5_2 : ruledOut p 5 2 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_6_1 : ruledOut p 6 1 = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem case_7_1 : ruledOut p 7 1 = true := by decide +kernel
end EgyptianCertificates.Record
namespace EgyptianCertificates.Record
private def shapes : List (ℕ × ℕ) := [(1,1),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),(1,9),(1,10),(1,11),(1,12),(1,13),(1,14),(1,15),(1,16),(1,17),(1,18),(1,19),(1,20),(1,21),(1,22),(1,23),(1,24),(1,25),(1,26),(1,27),(1,28),(1,29),(1,30),(1,31),(1,32),(1,33),(1,34),(1,35),(1,36),(1,37),(1,38),(1,39),(1,40),(1,41),(1,42),(1,43),(1,44),(1,45),(1,46),(1,47),(1,48),(1,49),(1,50),(1,51),(1,52),(1,53),(2,1),(2,2),(2,3),(2,4),(2,5),(2,6),(2,7),(2,8),(2,9),(2,10),(2,11),(2,12),(2,13),(3,1),(3,2),(3,3),(3,4),(3,5),(4,1),(4,2),(4,3),(5,1),(5,2),(6,1),(7,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem exhaustive : ∀ c : Fin 8, ∀ d : Fin 54, (0<c.val ∧ 0<d.val ∧ c.val^2*d.val<54) → (c.val,d.val) ∈ shapes := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem covered : ∀ q ∈ shapes, ruledOut p q.1 q.2 = true := by
  unfold shapes
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨case_1_1, case_1_2, case_1_3, case_1_4, case_1_5, case_1_6, case_1_7, case_1_8, case_1_9, case_1_10, case_1_11, case_1_12, case_1_13, case_1_14, case_1_15, case_1_16, case_1_17, case_1_18, case_1_19, case_1_20, case_1_21, case_1_22, case_1_23, case_1_24, case_1_25, case_1_26, case_1_27, case_1_28, case_1_29, case_1_30, case_1_31, case_1_32, case_1_33, case_1_34, case_1_35, case_1_36, case_1_37, case_1_38, case_1_39, case_1_40, case_1_41, case_1_42, case_1_43, case_1_44, case_1_45, case_1_46, case_1_47, case_1_48, case_1_49, case_1_50, case_1_51, case_1_52, case_1_53, case_2_1, case_2_2, case_2_3, case_2_4, case_2_5, case_2_6, case_2_7, case_2_8, case_2_9, case_2_10, case_2_11, case_2_12, case_2_13, case_3_1, case_3_2, case_3_3, case_3_4, case_3_5, case_4_1, case_4_2, case_4_3, case_5_1, case_5_2, case_6_1, case_7_1⟩
theorem lower_bound {m : ℕ} (hm : m<54) : ¬ AtCost p m := by
  rintro ⟨c,d,hc,hd,hm',hw⟩
  have hcl : c < 8 := by
    by_contra! h
    have hp := Nat.pow_le_pow_left h 2
    nlinarith [Nat.mul_le_mul_left (c^2) hd]
  have hdl : d < 54 := by
    have hp := Nat.pow_le_pow_left hc 2
    nlinarith [Nat.mul_le_mul_right d hp]
  exact ruledOut_sound hc hd (covered (c,d) (exhaustive ⟨c,hcl⟩ ⟨d,hdl⟩ ⟨hc,hd,hm'.trans_lt hm⟩)) hw
theorem no_smaller : ¬ ∃ m < 54, AtCost p m := by
  rintro ⟨m,hm,h⟩
  exact lower_bound hm h
end EgyptianCertificates.Record

namespace EgyptianCertificates.Record

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p_prime : p.Prime := by
  norm_num [p]

theorem residue : p % 24 = 1 ∧ p % 5 ≠ 1 := by decide

private def clean (n : ℕ) : Bool :=
  (List.range (n.sqrt+1)).all fun x =>
    decide (¬x∣n ∨ (x%4 ≠ 3 ∧ (n/x)%4 ≠ 3))

private theorem clean_sound {n : ℕ} (hn : 0<n) (chk : clean n = true)
    {q : ℕ} (hq : q%4 = 3) (hdiv : q ∣ n) : False := by
  obtain ⟨r,hr⟩ := hdiv
  have smaller (x y : ℕ) (hn' : n=x*y) (hl : x≤y) : x%4 ≠ 3 ∧ y%4 ≠ 3 := by
    have xp : 0<x := by by_contra! h; simp [show x=0 by omega] at hn'; omega
    have hsq : x ≤ n.sqrt := Nat.le_sqrt.mpr (hn' ▸ Nat.mul_le_mul_left x hl)
    have hmem : x ∈ List.range (n.sqrt+1) := List.mem_range.mpr (by omega)
    have h := of_decide_eq_true ((List.all_eq_true.mp chk) x hmem)
    have hu := h.resolve_left (not_not_intro (show x ∣ n from ⟨y,hn'⟩))
    simpa [hn',Nat.mul_div_cancel_left _ xp] using hu
  rcases le_total q r with hh|hh
  · exact (smaller q r hr hh).1 hq
  · exact (smaller r q (hr.trans (Nat.mul_comm _ _)) hh).2 hq

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem clean_one : clean (p+1) = true := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem clean_four : clean (p+4) = true := by decide +kernel

theorem divisor_hypothesis (q : ℕ) (hq : q%4=3) : ¬q∣p+1 ∧ ¬q∣p+4 :=
  ⟨clean_sound (by decide) clean_one hq, clean_sound (by decide) clean_four hq⟩

end EgyptianCertificates.Record
namespace EgyptianCertificates.Record

theorem minimum54 : p.Prime ∧ p % 24 = 1 ∧ p % 5 ≠ 1 ∧
    (∀ q : ℕ, q%4 = 3 → ¬q∣p+1 ∧ ¬q∣p+4) ∧
    AtCost p 54 ∧ ¬ ∃ m < 54, AtCost p m :=
  ⟨p_prime, residue.1, residue.2, divisor_hypothesis, attained, no_smaller⟩

end EgyptianCertificates.Record

#print axioms EgyptianCertificates.Record.minimum54
