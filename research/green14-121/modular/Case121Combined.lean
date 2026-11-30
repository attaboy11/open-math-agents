import Case121Part1
import Case121Part2
import Case121Part4

namespace OMA.W315FirstRed.WholeEndpoint121


def rootR121 : Nat := 1 <<< 121
def rootB121 : Nat := (1 <<< 217) ||| (((1 <<< 13) - 1) <<< 108)

theorem target121_of_closed (h : ClosedState 218 (rootR121, rootB121)) :
    OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H4_R1.H2 := by
  intro r h108 hp hmid h3 h15
  apply closed_to 121 (by decide) [] [] (by decide) (r_init := rootR121)
    (b_init := rootB121) _ _ h r h108 hp hmid (by simp) (by simp) h3 h15
  · dsimp only [Bit]
    decide +kernel
  · dsimp only [Bit]
    decide +kernel


theorem certified : OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H4_R1.H2 :=
  target121_of_closed (br 106 (br 132 Sub1.closed Sub2.closed) (br 102 OMA.W315FirstRed.branchClosed Sub4.closed))
end OMA.W315FirstRed.WholeEndpoint121
#print axioms OMA.W315FirstRed.WholeEndpoint121.certified
