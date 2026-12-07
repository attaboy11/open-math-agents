import SupportExtension
import WeightedMasks

namespace ElectricalFlow.SupportExtension
open Finset
open scoped Classical

/-- Reindex each row and column, including the denominators, clipping, and potentials. -/
theorem pullback {S T U V : Type*} [Fintype S] [Fintype T] [Fintype U] [Fintype V]
    (es : S ≃ U) (et : T ≃ V) (w : U → ℚ) (v : V → ℚ) (e : U → V → Prop) :
    system w v e → system (fun s => w (es s)) (fun t => v (et t)) (fun s t => e (es s) (et t)) := by
  let C := coeff w v e
  let C' := coeff (fun s => w (es s)) (fun t => v (et t)) (fun s t => e (es s) (et t))
  have eqc (s : S) (t : T) : C' s t = C (es s) (et t) := by
    have den := et.sum_comp (fun j => if e (es s) j then v j else 0)
    simp only [C,C',coeff,den]
  rintro ⟨mu,hmu,q,hfac,hcol⟩
  let M u := (∑ j, C u j*q j)/w u
  let M' (s : S) := (∑ j, C' s j*q (et j))/w (es s)
  have eqm (s : S) : M' s = M (es s) := by
    simp only [M',M,eqc]
    exact congrArg (· / w (es s)) (et.sum_comp (fun j => C (es s) j*q j))
  change (∀ u j, e u j → q j ≤ 1+M u) at hfac
  change (∀ j, (∑ u, C u j*(1+M u-q j)) = min (v j) (mu*∑ u,C u j)) at hcol
  refine ⟨mu,hmu,fun t => q (et t),?_,?_⟩
  · intro s t h
    change q (et t) ≤ 1+M' s
    rw [eqm]
    exact hfac _ _ h
  · intro t
    change (∑ s, C' s t*(1+M' s-q (et t))) = min (v (et t)) (mu*∑ s,C' s t)
    simp only [eqc,eqm]
    rw [es.sum_comp (fun u => C u (et t)*(1+M u-q (et t))),
      es.sum_comp (fun u => C u (et t))]
    exact hcol _

open RegisteredCuts

noncomputable def maskMass (n k : ℕ) (hn : 0<n) (hk : 0<k) (m : MaskLevel n k) : ℚ :=
  mass ((vertexMask n k hn hk).symm m).val

def maskEdge {n k : ℕ} (s : MaskLevel n (k+1)) (t : MaskLevel n k) : Prop :=
  ∃ i ∈ s.val, t.val=s.val.erase i

def maskSystem (n k : ℕ) (hn : 0<n) (hk : 0<k) : Prop :=
  system (maskMass n (k+1) hn (by omega)) (maskMass n k hn hk) maskEdge

/-- Supported tuple equations and cut-mask equations give exactly the same conditions. -/
theorem supported_iff_mask_system (n k : ℕ) (hn : 0<n) (hk : 0<k) :
    system (fun s : Vertex n (k+1) => mass s.val) (fun t : Vertex n k => mass t.val)
      (fun s t => cutEdge s.val t.val) ↔ maskSystem n k hn hk := by
  let es := vertexMask n (k+1) hn (by omega)
  let et := vertexMask n k hn hk
  have edges (s : Vertex n (k+1)) (t : Vertex n k) :
      maskEdge (es s) (et t) = cutEdge s.val t.val := propext (cutEdge_iff_mask hn hk s t).symm
  constructor
  · intro h
    have hp := pullback es.symm et.symm (fun s : Vertex n (k+1) => mass s.val)
      (fun t : Vertex n k => mass t.val) (fun s t => cutEdge s.val t.val) h
    have invEdges (s : MaskLevel n (k+1)) (t : MaskLevel n k) :
        cutEdge (es.symm s).val (et.symm t).val = maskEdge s t := by
      rw [← edges,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
    change system (fun s => mass (es.symm s).val) (fun t => mass (et.symm t).val) (fun s t => maskEdge s t)
    simpa only [invEdges] using hp
  · intro h
    have hp := pullback es et (maskMass n (k+1) hn (by omega)) (maskMass n k hn hk) maskEdge h
    simpa only [edges,maskMass,es,et,Equiv.symm_apply_apply] using hp

/-- A solution on only the two erasure-mask ranks satisfies every native tuple equation. -/
theorem native_of_mask_system (n k : ℕ) (hn : 0<n) (hk : 0<k) :
    maskSystem n k hn hk → flowSystem n k cutEdge :=
  fun h => native_of_supported _ _ ((supported_iff_mask_system n k hn hk).2 h)

end ElectricalFlow.SupportExtension
