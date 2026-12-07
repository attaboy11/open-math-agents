import SectorMass
import SectorCoverage

/-! The sector checker balances the multiplicities on the actual two cut-set levels. -/
namespace Ordered21.Mass
open Finset Check21 Packed21 CutIncidence.MaskCode RegisteredCuts

private theorem pop_le (d m : ℕ) : popDirect d m ≤ d := by
  induction d generalizing m with
  | zero => simp [popDirect]
  | succ d ih =>
    rw [popDirect]
    have := ih (m/2)
    omega

private theorem low_exact (k : ℕ) (hs : sevenOK = true) :
    (lowSeven[k]?).getD [] = (List.range 128).filter (fun x => popDirect 7 x == k) := by
  by_cases h : k<8
  · exact beq_iff_eq.mp ((List.all_eq_true.mp hs) _ (List.mem_range.mpr h))
  · have noidx : ¬ k < lowSeven.size := by exact h
    rw [getElem?_neg lowSeven k noidx]
    simp only [Option.getD_none]
    symm
    apply List.filter_eq_nil_iff.mpr
    intro m _
    have := pop_le 7 m
    simp [show popDirect 7 m ≠ k by omega]

theorem inner_sum (f : ℕ → ℕ) (k g : ℕ) (hk : 13≤k) (hg : g<8192)
    (h7 : sevenOK = true) :
    sectorMass f k g = ∑ l ∈ range 128, if popcount (128*g+l)=k then f (128*g+l) else 0 := by
  classical
  rw [sectorMass,lows,low_exact _ h7]
  rw [← List.sum_toFinset _ (List.nodup_range.filter _)]
  have hf : ((List.range 128).filter (fun m => popDirect 7 m == k-popDirect 13 g)).toFinset =
      (range 128).filter (fun m => popDirect 7 m = k-popDirect 13 g) := by
    ext i
    simp
  rw [hf,Finset.sum_filter]
  apply sum_congr rfl
  intro l hl
  have hlow := mem_range.mp hl
  have hword : 128*g+l<2^20 := by omega
  have pp := Ordered21.popDirect_split 7 13 (128*g+l)
  have pm := popDirect_mod 7 (128*g+l)
  have hdiv : (128*g+l)/128 = g := by omega
  have hmod : (128*g+l)%128 = l := by omega
  change popDirect 20 (128*g+l) = popDirect 7 (128*g+l) + popDirect 13 ((128*g+l)/128) at pp
  change popDirect 7 ((128*g+l)%128) = popDirect 7 (128*g+l) at pm
  rw [popDirect_eq hword, hdiv, ←pm, hmod] at pp
  have hle := pop_le 13 g
  have he : (popDirect 7 l = k-popDirect 13 g) ↔ (popcount (128*g+l)=k) := by omega
  simp only [he]

theorem mask_block_sum (N W : ℕ) (f : ℕ → ℕ) :
    (∑ i ∈ range (N*W), f i) = ∑ h ∈ range N, ∑ l ∈ range W, f (W*h+l) := by
  induction N with
  | zero => simp
  | succ n ih => rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ,Nat.mul_comm n W]

end Ordered21.Mass
