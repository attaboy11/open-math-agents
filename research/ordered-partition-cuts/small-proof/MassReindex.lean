import MassBlocks
namespace Ordered21.Mass
open Finset Check21 Packed21 CutIncidence.MaskCode RegisteredCuts
noncomputable def levelTotal (g k : ℕ) (f : ℕ → ℕ) : ℕ :=
  ∑ s : ↥((range g).powersetCard k), f (enc s.val)

theorem sum_over_masks (f : ℕ → ℕ) (k : ℕ) (hk : 13≤k) (h7 : sevenOK = true) :
    (∑ g ∈ range 8192, sectorMass f k g) =
    levelTotal 20 k f := by
  classical
  unfold levelTotal
  have R : (∑ g ∈ range 8192, sectorMass f k g) =
      ∑ m ∈ (range (2^20)).filter (fun m => popcount m=k), f m := by
    rw [sum_filter]
    rw [show (2^20 : ℕ) = 8192*128 by decide,mask_block_sum]
    apply sum_congr rfl
    intro g hg
    exact inner_sum f k g hk (mem_range.mp hg) h7
  rw [R]
  symm
  apply sum_bij (fun s _ => enc s.val)
  · intro s _
    exact mem_filter.mpr ⟨mem_range.mpr ((numericLevelEquiv 20 k s).property.1),
      (numericLevelEquiv 20 k s).property.2⟩
  · intro s _ t _ h
    exact Subtype.ext (enc_injective h)
  · intro m hm
    rcases mem_filter.mp hm with ⟨hl,hc⟩
    let x : {m : ℕ // m<2^20 ∧ popcount m=k} := ⟨m, mem_range.mp hl, hc⟩
    refine ⟨(numericLevelEquiv 20 k).symm x, mem_univ _, ?_⟩
    exact congrArg Subtype.val ((numericLevelEquiv 20 k).apply_symm_apply x)
  · intro _ _
    rfl

theorem native_of_total (n k l a G i j : ℕ) (f q : ℕ → ℕ)
    (hG : n-1=G) (hi : k-1=i) (hj : l-1=j)
    (h : levelTotal G i f = a*levelTotal G j q) :
    (∑ t : MaskLevel n k, f (enc t.val)) = a * ∑ s : MaskLevel n l, q (enc s.val) := by
  subst G
  subst i
  subst j
  exact h

end Ordered21.Mass
