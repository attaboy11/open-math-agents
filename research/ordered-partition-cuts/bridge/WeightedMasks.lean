import RegisteredCuts
import BooleanLevelEquiv

/-! Reindex the complete native weighted sums on the support by finite sets
of cut positions. No enumeration or ordering of machine words is assumed. -/
namespace RegisteredCuts
open Finset
open scoped Classical

abbrev Vertex (n k : ℕ) := {u : Fin k → Fin (n+1) // Supported u}
abbrev MaskLevel (n k : ℕ) := ↥((range (n-1)).powersetCard (k-1))

/-- Reading off the entries is a bijection between supported native tuples and
positive lists of the given total and length, including empty ranks. -/
noncomputable def tupleParts (n k : ℕ) : Vertex n k ≃ CutIncidence.PositiveParts n k := by
  let f : Vertex n k → CutIncidence.PositiveParts n k := fun u =>
    ⟨parts u.val, by simpa [parts] using u.property.1,
      by simpa [parts,List.sum_ofFn] using u.property.2, by simp [parts]⟩
  apply Equiv.ofBijective f
  constructor
  · intro u v h
    have he : parts u.val = parts v.val := congrArg Subtype.val h
    apply Subtype.ext
    funext i
    apply Fin.ext
    have hi := congrArg (fun l : List ℕ => l[i.val]?) he
    simpa [parts,i.isLt] using hi
  · intro L
    have hl := L.property.2.2
    have htotal := L.property.2.1
    have hindex (i : Fin k) : i.val<L.val.length := by rw [hl]; exact i.isLt
    let u : Fin k → Fin (n+1) := fun i =>
      ⟨L.val[i.val]'(hindex i), by
        have h := List.le_sum_of_mem (List.getElem_mem (l := L.val) (hindex i))
        omega⟩
    have hu : parts u = L.val := by
      apply List.ext_getElem (by simp [parts,hl])
      intro i hi hj
      simp [parts,u]
    have hpos := L.property.1
    have hsum := L.property.2.1
    rw [← hu] at hpos hsum
    exact ⟨⟨u, by simpa [parts] using hpos, by simpa [parts,List.sum_ofFn] using hsum⟩,
      Subtype.ext hu⟩

/-- Position i in the Boolean set encodes the cut after mass i+1. -/
noncomputable def vertexMask (n k : ℕ) (hn : 0<n) (hk : 0<k) :
    Vertex n k ≃ MaskLevel n k := (tupleParts n k).trans (CutIncidence.levelEquiv n k hn hk)

@[simp] theorem vertexMask_val {n k : ℕ} (hn : 0<n) (hk : 0<k) (v : Vertex n k) :
    (vertexMask n k hn hk v).val = CutIncidence.mask (parts v.val) := rfl

theorem sum_over_support {n k : ℕ} (f : (Fin k → Fin (n+1)) → ℚ)
    (hoff : ∀ t, ¬Supported t → f t=0) : (∑ t, f t) = ∑ v : Vertex n k, f v.val := by
  classical
  rw [←Fintype.sum_subtype_add_sum_subtype Supported f]
  have hzero : (∑ i : {t : Fin k → Fin (n+1) // ¬Supported t}, f i.val) = 0 :=
    Finset.sum_eq_zero (fun t _ => hoff t.val t.property)
  rw [hzero,add_zero]

/-- Reindex any native summand which vanishes off the registered support.
The inverse in this formula reconstructs the original bounded tuple. -/
theorem sum_over_masks {n k : ℕ} (hn : 0<n) (hk : 0<k)
    (f : (Fin k → Fin (n+1)) → ℚ) (hoff : ∀ t, ¬Supported t → f t=0) :
    (∑ t, f t) = ∑ m : MaskLevel n k, f ((vertexMask n k hn hk).symm m).val := by
  rw [sum_over_support f hoff]
  exact ((vertexMask n k hn hk).symm.sum_comp (fun t => f t.val)).symm

/-- In particular, any weighted observable transports without an extra hypothesis. -/
theorem weighted_sum_masks {n k : ℕ} (hn : 0<n) (hk : 0<k)
    (f : (Fin k → Fin (n+1)) → ℚ) :
    (∑ t, mass t * f t) = ∑ m : MaskLevel n k,
      let t := ((vertexMask n k hn hk).symm m).val; mass t * f t := by
  apply sum_over_masks
  intro t ht
  have hm : mass t=0 := by
    unfold mass
    rw [if_neg (show ¬((∀ i, 0<(t i).val) ∧ ∑ i,(t i).val=n) from ht)]
    rfl
  simp [hm]

/-- The registered edge between two supported tuples is exactly erasure of
one occupied position in their respective subset coordinates. -/
theorem cutEdge_iff_mask {n k : ℕ} (hn : 0<n) (hk : 0<k)
    (s : Vertex n (k+1)) (t : Vertex n k) :
    cutEdge s.val t.val ↔ ∃ i ∈ (vertexMask n (k+1) hn (by omega) s).val,
      (vertexMask n k hn hk t).val = (vertexMask n (k+1) hn (by omega) s).val.erase i := by
  simp only [vertexMask_val]
  let A := tupleParts n (k+1) s
  let B := tupleParts n k t
  have hs : A.val.sum=B.val.sum := A.property.2.1.trans B.property.2.1.symm
  change (Supported t.val ∧ Supported s.val ∧ ∃ c ∈ CutIncidence.cuts A.val,
    CutIncidence.cuts B.val=(CutIncidence.cuts A.val).erase c) ↔ _
  rw [and_iff_right t.property,and_iff_right s.property,
    ←CutIncidence.merge_iff_cut A.val B.val A.property.1 B.property.1 hs]
  exact CutIncidence.merge_iff_mask A.val B.val A.property.1 B.property.1 hs

/-- The denominator normalizing the current in a registered fine row is a
sum over the immediate lower masks with their native multinomial masses. -/
theorem neighbor_mass_sum {n k : ℕ} (hn : 0<n) (hk : 0<k) (s : Vertex n (k+1)) :
    (∑ t, if cutEdge s.val t then mass t else 0) =
      ∑ m : MaskLevel n k, if ∃ i ∈ (vertexMask n (k+1) hn (by omega) s).val,
        m.val=(vertexMask n (k+1) hn (by omega) s).val.erase i
      then mass ((vertexMask n k hn hk).symm m).val else 0 := by
  classical
  rw [sum_over_masks hn hk _ (by intro t ht; simp [cutEdge,ht])]
  apply Finset.sum_congr rfl
  intro m _
  rw [cutEdge_iff_mask hn hk s ((vertexMask n k hn hk).symm m),Equiv.apply_symm_apply]

end RegisteredCuts
