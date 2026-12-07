import SectorCoverage
import Neighbors21
import SumResidual
import CheckedWeights

namespace Ordered21
open RegisteredCuts ElectricalFlow.SupportExtension ElectricalFlow.ExactCertificate
open Finset CutIncidence.MaskCode
open scoped Classical

def W (m : ℕ) := Check21.row m % 2048
def V (m : ℕ) := Check21.col m % 1024
def Z (m : ℕ) := (Check21.row m >>> 11) % 16384
def N (m : ℕ) := Check21.row m >>> 25
def Q (m : ℕ) := Check21.col m >>> 10
def A (m : ℕ) := W m * (Packed21.scale / Z m)
def B (m : ℕ) := N m * (Packed21.scale / Z m)

def rowStep (m b : ℕ) (a : ℕ × ℕ × ℕ) :=
  (a.1 + V (m-b), a.2.1 + V (m-b)*Q (m-b), min a.2.2 (V (m-b)))
def colStep (m q b : ℕ) (a : ℕ × ℕ) :=
  (a.1 + A (m+b), a.2 + A (m+b)*((Packed21.den-q)*Packed21.scale + B (m+b)))
def innerRow m := Check21.foldBits (rowStep m) 20 m 1 (0,0,1024)

theorem row_values (s : Fine) (hc : Check21.checkRow (enc s.val)=true) :
    let m := enc s.val
    0 < Z m ∧ Z m ∣ Packed21.scale ∧
      Z m = ∑ t ∈ cols s, V (enc t.val) ∧
      N m = ∑ t ∈ cols s, V (enc t.val) * Q (enc t.val) ∧
      ∀ t∈cols s, 3*Z m ≤ 2*W m*V (enc t.val) := by
  let m := enc s.val
  change (((((W m*Check21.partProd 20 m 1 == 60480 && Z m != 0) && Packed21.scale % Z m == 0)
    && Z m == (innerRow m).1) && N m == (innerRow m).2.1) && 2*W m*(innerRow m).2.2 >= 3*Z m) = true at hc
  simp only [Bool.and_eq_true_iff, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hc
  have hs : s.val ⊆ range 20 := (mem_powersetCard.mp s.property).1
  have hz := foldBits_delete_sum hs (rowStep m) (fun a => a.1) V (by intros; rfl) (0,0,1024)
  have hn := foldBits_delete_sum hs (rowStep m) (fun a => a.2.1) (fun t => V t*Q t) (by intros; rfl) (0,0,1024)
  refine ⟨Nat.pos_of_ne_zero hc.1.1.1.1.2, Nat.dvd_of_mod_eq_zero hc.1.1.1.2,?_,?_,?_⟩
  · rw [hc.1.1.2]
    exact (hz.trans (zero_add _)).trans (erase_sum s (fun S => V (enc S)))
  · rw [hc.1.2]
    exact (hn.trans (zero_add _)).trans (erase_sum s (fun S => V (enc S)*Q (enc S)))
  · intro t ht
    obtain ⟨i,hi,h⟩ := mem_cols.mp ht
    have hm := foldBits_le_each (rowStep m) (fun a => a.2.2) (fun b => V (m-b))
      (by intros; exact min_le_left ..) (by intros; exact min_le_right ..)
      (mem_range.mp (hs hi)) ((bit_enc s.val i).mpr hi) 1 (0,0,1024)
    rw [one_mul] at hm
    rw [h,enc_erase hi]
    exact hc.2.trans (Nat.mul_le_mul_left _ hm)

theorem column_sums (t : Coarse) (q : ℕ) :
    (Check21.colSums (enc t.val) q).1 = ∑ s ∈ rows t, A (enc s.val) ∧
    (Check21.colSums (enc t.val) q).2 =
      ∑ s ∈ rows t, A (enc s.val) * ((Packed21.den-q)*Packed21.scale+B (enc s.val)) := by
  let m := enc t.val
  have ht : t.val ⊆ range 20 := (mem_powersetCard.mp t.property).1
  have h1 := foldBits_insert_sum ht (colStep m q) (fun a => a.1) A (by intros; rfl) (0,0)
  have h2 := foldBits_insert_sum ht (colStep m q) (fun a => a.2)
    (fun s => A s*((Packed21.den-q)*Packed21.scale + B s)) (by intros; rfl) (0,0)
  constructor
  · exact (h1.trans (zero_add _)).trans (insert_sum t (fun S => A (enc S)))
  · exact (h2.trans (zero_add _)).trans (insert_sum t
      (fun S => A (enc S)*((Packed21.den-q)*Packed21.scale+B (enc S))))

theorem column_result (t : Coarse) (hc : 0 < Check21.checkedCap (enc t.val)) :
    let m := enc t.val
    5*Q m < Packed21.den ∧ Check21.checkCol m=true ∧
    Check21.checkedCap m-1 = V m * min (Packed21.capDen*Packed21.scale)
      (Packed21.capNum * ∑ s ∈ rows t, A (enc s.val)) ∧
    columnNumerator (rows t) (fun s=>A (enc s.val)) (fun s=>B (enc s.val))
      Packed21.den Packed21.scale (Q m) (V m) Packed21.capNum Packed21.capDen * 116280000
      < Check21.residualDen := by
  let m:=enc t.val
  have e : Check21.checkedCap m = (if Check21.checkCol m then V m *
      min (Packed21.capDen*Packed21.scale) (Packed21.capNum*(Check21.colSums m (Q m)).1)+1 else 0) := rfl
  change 0 < Check21.checkedCap m at hc
  rw [e] at hc
  split at hc
  next good =>
    have hh := good
    simp only [Check21.checkCol,Bool.and_eq_true_iff,beq_iff_eq,decide_eq_true_eq] at hh
    have h1 := (column_sums t (Q m)).1
    have h2 := (column_sums t (Q m)).2
    refine ⟨hh.1.2, good, ?_, ?_⟩
    · rw [e,if_pos good, Nat.add_sub_cancel, h1]
    · unfold columnNumerator
      rw [← h1, ← h2]
      exact hh.2
  next => omega

end Ordered21
