import BipartiteSoundness
import SupportExtension

namespace ElectricalFlow.SupportExtension
open Finset
open scoped Classical
open Bipartite

/-- An explicit error certificate on any finite supported network yields exactly the
coarse-potential clipping and current equations used by the registered target. -/
theorem system_of_column_budget {S T : Type*} [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]
    (w : S → ℚ) (v : T → ℚ) (e : S → T → Prop) (mu : ℚ) (hmu : 1 ≤ mu)
    (c : S → T → ℚ) (hcoeff : c = coeff w v e) (hc : ∀ s t, 0 ≤ c s t)
    (he : ∀ s t, e s t → 0 < c s t) (hw : ∀ s, w s ≠ 0)
    (hrows : ∀ s, ∑ t, c s t = w s) (ref : S ⊕ T)
    (conn : ∀ u, Relation.ReflTransGen (fun i j => 0 < weight c i j) ref u)
    (d : T → ℚ) (hd : ∀ t, d t = min (v t) (mu * ∑ s, c s t))
    (mass : ∑ t, d t = ∑ t, ∑ s, c s t)
    (p : S ⊕ T → ℚ) (hr : ∀ s, ∑ t, c s t*(p (.inl s)-p (.inr t)) = 0)
    (C F R : ℚ) (hF : 0 ≤ F) (herr : R < C*F)
    (hbudget : ∑ t, max 0 (load c p t-d t) ≤ R)
    (hmin : ∀ s t, 0 < c s t → C ≤ c s t)
    (hlower : ∀ s t, 0 < c s t → F ≤ 1+(p (.inl s)-p (.inr t))) : system w v e := by
  obtain ⟨f,hf,hload,hpos⟩ :=
    of_positive_column_budget c hc ref conn d mass p hr C F R hF herr hbudget hmin hlower
  obtain ⟨q,hq,hqload⟩ := extract_coarse_potential c w d hw hrows f hf hload hpos
  subst c
  exact ⟨mu,hmu,q,fun s t h => hq s t (he s t h),fun t => (hqload t).trans (hd t)⟩

end ElectricalFlow.SupportExtension
