import IncidenceTables
import RowScaling
import PositiveSystem
import ScaleSystem
import Mass21
import MaskConnected

/-! The rational network underlying the packed (21,15) certificate. -/
namespace Ordered21
open RegisteredCuts ElectricalFlow ElectricalFlow.SupportExtension ElectricalFlow.Bipartite
open Finset CutIncidence.MaskCode ElectricalFlow.ExactCertificate
open scoped Classical

abbrev R := Packed21.scale
abbrev D := Packed21.den
abbrev U := Packed21.capNum
abbrev M := Packed21.capDen

def w (s : Fine) : ℕ := W (enc s.val)
def z (s : Fine) : ℕ := Z (enc s.val)
def n (s : Fine) : ℕ := N (enc s.val)
def a (s : Fine) : ℕ := A (enc s.val)
def b (s : Fine) : ℕ := B (enc s.val)
def v (t : Coarse) : ℕ := V (enc t.val)
def q (t : Coarse) : ℕ := Q (enc t.val)
def mu : ℚ := (U:ℚ)/M
noncomputable def c (s : Fine) (t : Coarse) : ℚ :=
  if maskEdge s t then (v t:ℚ)*a s/R else 0
def trial : Fine ⊕ Coarse → ℚ := Sum.elim (fun s => (b s:ℚ)/((D:ℚ)*R)) (fun t => (q t:ℚ)/D)
noncomputable def demand (t : Coarse) : ℚ := min (v t:ℚ) (mu * ∑ s,c s t)

theorem rpos : 0<R := by decide +kernel
theorem dpos : 0<D := by decide +kernel
theorem mpos : 0<M := by decide +kernel
theorem mu_ge_one : 1 ≤ mu := by
  unfold mu
  rw [le_div_iff₀ (by exact_mod_cast mpos)]
  norm_num [Packed21.capNum,Packed21.capDen]

abbrev checkedRows := ∀ s : Fine, Check21.checkRow (enc s.val)=true
abbrev checkedCols := ∀ t : Coarse, 0<Check21.checkedCap (enc t.val)

theorem wz (h : checkedRows) (s : Fine) : (a s:ℚ)/R=(w s:ℚ)/z s :=
  ElectricalFlow.Scaling.lcm_ratio (w s) R (z s) rpos (row_values s (h s)).1 (row_values s (h s)).2.1

theorem rowZ (h : checkedRows) (s : Fine) : (z s:ℚ)=∑ t∈cols s,(v t:ℚ) := by
  exact_mod_cast (row_values s (h s)).2.2.1

theorem rowN (h : checkedRows) (s : Fine) : (n s:ℚ)=∑ t∈cols s,(v t:ℚ)*(q t:ℚ) := by
  exact_mod_cast (row_values s (h s)).2.2.2.1

theorem coeff_correct (h : checkedRows) : c = coeff (fun s=>(w s:ℚ)) (fun t=>(v t:ℚ)) maskEdge := by
  funext s t
  unfold c coeff
  by_cases e : maskEdge s t
  · simp only [if_pos e]
    rw [← Finset.sum_filter]
    change _ = (w s:ℚ)*v t/(∑ u∈cols s,(v u:ℚ))
    rw [← rowZ h s, mul_div_assoc,wz h s]
    ring
  · simp [e]

theorem fine_pos (h : checkedRows) (s : Fine) : 0 < w s := by
  have hh := ReviewedMask.checkRow_weight (h s)
  by_contra! hz
  change W (enc s.val) ≤ 0 at hz
  have he : Check21.row (enc s.val)%2048=0 := Nat.eq_zero_of_le_zero hz
  simp [he] at hh

theorem coeff_nonneg (s : Fine) (t : Coarse) : 0 ≤ c s t := by
  unfold c
  split_ifs <;> positivity

theorem coeff_lower (h : checkedRows) (s : Fine) (t : Coarse) (e : maskEdge s t) : (3:ℚ)/2 ≤ c s t := by
  rw [c,if_pos e,mul_div_assoc,wz h s]
  have hh := (row_values s (h s)).2.2.2.2 t (mem_cols.mpr e)
  have hp : 0 < (z s:ℚ) := by exact_mod_cast (row_values s (h s)).1
  rw [← mul_div_assoc,div_le_div_iff₀ (by norm_num) hp]
  have hl : (3:ℚ)*z s ≤ 2*w s*v t := by exact_mod_cast hh
  nlinarith only [hl]

theorem coeff_rows (h : checkedRows) (s : Fine) : (∑ t,c s t)=(w s:ℚ) := by
  simp only [c, ← Finset.sum_filter]
  change (∑ t∈cols s,(v t:ℚ)*a s/R) = _
  simp only [mul_div_assoc, ← sum_mul,← rowZ h s,wz h s]
  field_simp [show (z s:ℚ) ≠ 0 by exact_mod_cast (row_values s (h s)).1.ne']

theorem coeff_cols (t : Coarse) : (∑ s, c s t)=(v t:ℚ)*(∑ s∈rows t,(a s:ℚ))/R := by
  simp only [c,← Finset.sum_filter]
  change (∑ s∈rows t,(v t:ℚ)*a s/R)=_
  rw [← Finset.sum_div,← Finset.mul_sum]

theorem b_mean (h : checkedRows) (s : Fine) : (b s:ℚ)/R =
    (∑ t∈cols s,(v t:ℚ)*q t)/z s := by
  have he : B (enc s.val)=(R/z s)*(∑ t ∈ cols s, v t*q t) := by
    unfold v q
    rw [← (row_values s (h s)).2.2.2.1]; exact Nat.mul_comm .. 
  change ((B (enc s.val):ℕ):ℚ)/R=_
  rw [he]
  exact ElectricalFlow.Scaling.encoded_mean (cols s) v q R (z s) rpos
    (row_values s (h s)).1 (row_values s (h s)).2.1

theorem trial_rows (h : checkedRows) (s : Fine) :
    (∑ t,c s t*(trial (.inl s)-trial (.inr t)))=0 := by
  simp only [trial,Sum.elim_inl,Sum.elim_inr,c,ite_mul,zero_mul,← Finset.sum_filter]
  change (∑ t∈cols s, ((v t:ℚ)*a s/R)*((b s:ℚ)/((D:ℚ)*R)-(q t:ℚ)/D))=0
  have hd : (D:ℚ)≠0 := by exact_mod_cast dpos.ne'
  have hz : (z s:ℚ)≠0 := by exact_mod_cast (row_values s (h s)).1.ne'
  calc
    _ = ((a s:ℚ)/R/D)*(((∑ t∈cols s,(v t:ℚ)) * ((b s:ℚ)/R))-
        (∑ t∈cols s,(v t:ℚ)*q t)) := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      ring
    _ = 0 := by rw [← rowZ h s,b_mean h s]; field_simp; ring

theorem trial_lower (hc : checkedCols) (s : Fine) (t : Coarse) :
    (4:ℚ)/5 ≤ 1+(trial (.inl s)-trial (.inr t)) := by
  have hq := (column_result t (hc t)).1
  change (4:ℚ)/5 ≤ 1+((b s:ℚ)/((D:ℚ)*R)-(q t:ℚ)/D)
  have pos : 0 ≤ (b s:ℚ)/((D:ℚ)*R) := by positivity
  have hd : 0<(D:ℚ) := by exact_mod_cast dpos
  have hgt : (q t:ℚ)/D < 1/5 := by
    rw [div_lt_div_iff₀ hd (by norm_num)]
    have hh : (5:ℚ)*q t < D := by exact_mod_cast hq
    nlinarith
  linarith

end Ordered21
