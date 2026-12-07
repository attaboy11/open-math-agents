import Mathlib

namespace PentReview
open Finset
private def witness (i j k : Fin 8) : Bool :=
  (0xc0000000000000000000000000000000c0c0f00000000080c0e0f0f000000080c0c0f0d0c000 : ℕ).testBit
    (64*i.val+8*j.val+k.val)

private def convex4 (a b c d : Fin 8) : Prop :=
  witness a b c = witness a b d ∧ witness a c d = witness b c d

private theorem packet : ∀ a b c d : Fin 8, a < b → b < c → c < d →
    (witness a b c = witness a c d → witness a b d = witness a b c) ∧
    (witness a b d = witness b c d → witness a c d = witness a b d) ∧
    (witness a b c = witness b c d → witness a b d = witness a b c) := by decide +kernel

private theorem avoid : ∀ a b c d e : Fin 8, a<b → b<c → c<d → d<e →
    ¬(convex4 a b c d ∧ convex4 a b c e ∧ convex4 a b d e ∧ convex4 a c d e ∧ convex4 b c d e) := by
  unfold convex4
  decide +kernel

/-- Eight labels need not contain the five-point configuration from the registry's nine-label theorem. -/
theorem sharp_eight :
    ∃ σ : Fin 8 → Fin 8 → Fin 8 → Bool,
    (∀ a b c d : Fin 8, a<b → b<c → c<d →
      (σ a b c = σ a c d → σ a b d = σ a b c) ∧
      (σ a b d = σ b c d → σ a c d = σ a b d) ∧
      (σ a b c = σ b c d → σ a b d = σ a b c)) ∧
    ¬∃ S : Finset (Fin 8), S.card=5 ∧
      ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a<b → b<c → c<d →
        σ a b c = σ a b d ∧ σ a c d = σ b c d := by
  refine ⟨witness,packet,?_⟩
  rintro ⟨s,cs,hs⟩
  let f := s.orderEmbOfFin cs
  have test (a b c d : Fin 5) (ab : a<b) (bc : b<c) (cd : c<d) : convex4 (f a) (f b) (f c) (f d) :=
    hs _ (s.orderEmbOfFin_mem cs _) _ (s.orderEmbOfFin_mem cs _) _ (s.orderEmbOfFin_mem cs _)
      _ (s.orderEmbOfFin_mem cs _) (f.strictMono ab) (f.strictMono bc) (f.strictMono cd)
  exact avoid _ _ _ _ _ (f.strictMono (by decide : (0:Fin 5)<1)) (f.strictMono (by decide : (1:Fin 5)<2))
    (f.strictMono (by decide : (2:Fin 5)<3)) (f.strictMono (by decide : (3:Fin 5)<4))
    ⟨test _ _ _ _ (by decide) (by decide) (by decide),test _ _ _ _ (by decide) (by decide) (by decide),
     test _ _ _ _ (by decide) (by decide) (by decide),test _ _ _ _ (by decide) (by decide) (by decide),
     test _ _ _ _ (by decide) (by decide) (by decide)⟩
end PentReview
#print axioms PentReview.sharp_eight
