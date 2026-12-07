import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1
import OMAReductions.R_Erdos107_erdos_107_R2_H2_R3

/-! The older registered H1 was proved by marcusbuffett in upstream #2340.
This adapter identifies the two registered propositions without importing either proof. -/
namespace NineLabelReview

private theorem packet_iff (a b c d : Bool) :
    ((a = b ∧ b = c) ∨ (a = b ∧ c = d) ∨ (b = c ∧ c = d)) ↔
    ((a = c → b = a) ∧ (b = d → c = b) ∧ (a = d → b = a)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem prior_iff_current :
    OMA.R_Erdos107_erdos_107_R1_H1_R1.H1 ↔
      OMA.R_Erdos107_erdos_107_R2_H2_R3.H1 := by
  constructor
  · intro old col h
    apply old col
    intro a b c d hab hbc hcd
    exact (packet_iff _ _ _ _).mpr (h a b c d hab hbc hcd)
  · intro cur col
    dsimp only
    intro h
    apply cur col
    intro a b c d hab hbc hcd
    exact (packet_iff _ _ _ _).mp (h a b c d hab hbc hcd)

#print axioms prior_iff_current
end NineLabelReview
