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
