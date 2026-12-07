import Consequences21
import CheckerNeighbors
import WeightedMasks

/-! An accepted top-level sector certificate certifies every registered mask at (21,15). -/
namespace Ordered21
open CutIncidence.MaskCode Finset RegisteredCuts

theorem popDirect_split (k l m : ℕ) :
    Check21.popDirect (k+l) m = Check21.popDirect k m + Check21.popDirect l (m/2^k) := by
  induction k generalizing m with
  | zero => simp [Check21.popDirect]
  | succ k ih =>
    rw [Nat.succ_add,Check21.popDirect,Check21.popDirect,ih]
    simp [Nat.div_div_eq_div_mul,pow_succ',Nat.add_assoc]

theorem low_mem {m k : ℕ} (hm : m<2^20) (hk : popcount m=k)
    (hs : Check21.sevenOK = true) :
    m%128 ∈ (Check21.lowSeven[k - Check21.popDirect 13 (m/128)]?).getD [] := by
  have hpop := popDirect_eq hm
  have split := popDirect_split 7 13 m
  have low := popDirect_mod 7 m
  have hlo : m % 128 < 2^7 := by simpa using Nat.mod_lt m (by decide : 0<128)
  have bound : Check21.popDirect 7 (m % 128) ≤ 7 := by
    rw [popDirect_sum]
    exact le_trans (Finset.sum_le_sum (fun _ _ => show (if _ then 1 else 0 : ℕ) ≤ 1 by split <;> decide)) (by simp)
  have he : k - Check21.popDirect 13 (m/128) = Check21.popDirect 7 (m%128) := by
    change Check21.popDirect 20 m = Check21.popDirect 7 m + Check21.popDirect 13 (m/128) at split
    change Check21.popDirect 7 (m%128) = _ at low
    omega
  simp only [Check21.sevenOK,List.all_eq_true] at hs
  have hl := beq_iff_eq.mp (hs _ (List.mem_range.mpr (by omega : Check21.popDirect 7 (m%128)<8)))
  rw [he,hl]
  simp [List.mem_filter,List.mem_range,Nat.mod_lt _ (by decide : 0<128)]

theorem checks_of_root {m : ℕ} (hm : m<2^20) (hs : Check21.sevenOK = true)
    (hr : Check21.sectorTree 13 0 = true) :
    (popcount m=15 → Check21.checkRow m=true) ∧
    (popcount m=14 → 0<Check21.checkedCap m) := by
  have hdiv : m/128<2^13 := by omega
  have hc := Check21.sector_of_tree 13 0 (m/128) hdiv hr
  simp only [Nat.zero_mul,Nat.zero_add] at hc
  constructor
  · intro hp
    simpa [Nat.mul_div_cancel', Nat.div_add_mod] using
      Check21.row_of_sector (m/128) (m%128) hc (low_mem hm hp hs)
  · intro hp
    simpa [Nat.div_add_mod] using
      Check21.col_of_sector (m/128) (m%128) hc (low_mem hm hp hs)

theorem row_covered (hs : Check21.sevenOK = true) (hr : Check21.sectorTree 13 0 = true)
    (s : MaskLevel 21 16) : Check21.checkRow (enc s.val)=true := by
  obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp s.property
  exact (checks_of_root ((enc_lt_iff_subset _ 20).mpr hsub) hs hr).1 ((popcount_enc _).trans hcard)

theorem col_covered (hs : Check21.sevenOK = true) (hr : Check21.sectorTree 13 0 = true)
    (t : MaskLevel 21 15) : 0 < Check21.checkedCap (enc t.val) := by
  obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp t.property
  exact (checks_of_root ((enc_lt_iff_subset _ 20).mpr hsub) hs hr).2 ((popcount_enc _).trans hcard)

end Ordered21
