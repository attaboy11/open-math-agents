import InputCNF
import Std.Tactic.BVDecide.LRAT.Checker

namespace OMA.Endpoint120

open Std.Tactic.BVDecide

theorem h4OfLRAT (a b d : Array LRAT.IntAction)
    (ha : LRAT.check a (caseFormula 120))
    (hb : LRAT.check b (caseFormula 121))
    (hd : LRAT.check d (caseFormula 122)) :
    OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1.H4 :=
  h4OfUnsat (LRAT.check_sound a _ ha) (LRAT.check_sound b _ hb) (LRAT.check_sound d _ hd)

end OMA.Endpoint120
