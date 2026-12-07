import WeightedMasks
import SupportExtension

/-! Restrict a solution on all registered tuples to its two support levels.
The converse is `ElectricalFlow.SupportExtension.native_of_supported`. -/
namespace RegisteredCuts
open ElectricalFlow.SupportExtension
open Finset
open scoped Classical

noncomputable def supportedSystem (n k : ℕ) : Prop :=
  system (fun s : Vertex n (k+1) => mass s.val) (fun t : Vertex n k => mass t.val)
    (fun s t => cutEdge s.val t.val)

theorem native_iff_supported (n k : ℕ) :
    flowSystem n k cutEdge ↔ supportedSystem n k := by
  refine ⟨?_, native_of_supported n k⟩
  let C := coeff (@mass n (k+1)) (@mass n k) cutEdge
  let B := coeff (fun s : Vertex n (k+1) => mass s.val) (fun t : Vertex n k => mass t.val)
    (fun s t => cutEdge s.val t.val)
  have offrow (s) (hs : ¬Supported s) (t) : C s t = 0 := by simp [C,coeff,cutEdge,hs]
  have offcol (s) (t) (ht : ¬Supported t) : C s t = 0 := by simp [C,coeff,cutEdge,ht]
  have coeffeq (s : Vertex n (k+1)) (t : Vertex n k) : C s.val t.val = B s t := by
    have d := sum_over_support (fun u => if cutEdge s.val u then mass u else 0)
      (fun u hu => if_neg (fun h => hu h.1))
    simp only [C,B,coeff,d]
  rintro ⟨mu,hmu,q,edges,columns⟩
  let M s := (∑ t, C s t*q t)/mass s
  let A (s : Vertex n (k+1)) := (∑ t : Vertex n k, B s t*q t.val)/mass s.val
  have mean (s : Vertex n (k+1)) : M s.val = A s := by
    have h := sum_over_support (fun t => C s.val t*q t) (fun t ht => by rw [offcol _ _ ht,zero_mul])
    simp only [A,M,h,coeffeq]
  change (∀ s t, cutEdge s t → q t ≤ 1 + M s) at edges
  change (∀ t, (∑ s, C s t*(1+M s-q t)) = min (mass t) (mu*∑ s, C s t)) at columns
  refine ⟨mu,hmu,fun t => q t.val,?_,?_⟩
  · intro s t he
    change q t.val ≤ 1 + A s
    rw [←mean]
    exact edges _ _ he
  · intro t
    change (∑ s, B s t*(1+A s-q t.val)) = min (mass t.val) (mu*∑ s, B s t)
    have col := columns t.val
    have f := sum_over_support (fun s => C s t.val*(1+M s-q t.val))
      (fun s hs => by rw [offrow _ hs _,zero_mul])
    have g := sum_over_support (fun s => C s t.val) (fun s hs => offrow _ hs _)
    simpa only [f,g,coeffeq,mean] using col

end RegisteredCuts
