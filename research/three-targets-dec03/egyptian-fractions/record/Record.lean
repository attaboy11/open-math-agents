import Cases0
import Cases1
import Cases2
import Cases3
import Cases4
import Cases5
import Cases6
import Cases7
namespace EgyptianCertificates.Record
private def shapes : List (ℕ × ℕ) := [(1,1),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),(1,9),(1,10),(1,11),(1,12),(1,13),(1,14),(1,15),(1,16),(1,17),(1,18),(1,19),(1,20),(1,21),(1,22),(1,23),(1,24),(1,25),(1,26),(1,27),(1,28),(1,29),(1,30),(1,31),(1,32),(1,33),(1,34),(1,35),(1,36),(1,37),(1,38),(1,39),(1,40),(1,41),(1,42),(1,43),(1,44),(1,45),(1,46),(1,47),(1,48),(1,49),(1,50),(1,51),(1,52),(1,53),(2,1),(2,2),(2,3),(2,4),(2,5),(2,6),(2,7),(2,8),(2,9),(2,10),(2,11),(2,12),(2,13),(3,1),(3,2),(3,3),(3,4),(3,5),(4,1),(4,2),(4,3),(5,1),(5,2),(6,1),(7,1)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem exhaustive : ∀ c : Fin 8, ∀ d : Fin 54, (0<c.val ∧ 0<d.val ∧ c.val^2*d.val<54) → (c.val,d.val) ∈ shapes := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem covered : ∀ q ∈ shapes, ruledOut p q.1 q.2 = true := by
  unfold shapes
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨case_1_1, case_1_2, case_1_3, case_1_4, case_1_5, case_1_6, case_1_7, case_1_8, case_1_9, case_1_10, case_1_11, case_1_12, case_1_13, case_1_14, case_1_15, case_1_16, case_1_17, case_1_18, case_1_19, case_1_20, case_1_21, case_1_22, case_1_23, case_1_24, case_1_25, case_1_26, case_1_27, case_1_28, case_1_29, case_1_30, case_1_31, case_1_32, case_1_33, case_1_34, case_1_35, case_1_36, case_1_37, case_1_38, case_1_39, case_1_40, case_1_41, case_1_42, case_1_43, case_1_44, case_1_45, case_1_46, case_1_47, case_1_48, case_1_49, case_1_50, case_1_51, case_1_52, case_1_53, case_2_1, case_2_2, case_2_3, case_2_4, case_2_5, case_2_6, case_2_7, case_2_8, case_2_9, case_2_10, case_2_11, case_2_12, case_2_13, case_3_1, case_3_2, case_3_3, case_3_4, case_3_5, case_4_1, case_4_2, case_4_3, case_5_1, case_5_2, case_6_1, case_7_1⟩
theorem lower_bound {m : ℕ} (hm : m<54) : ¬ AtCost p m := by
  rintro ⟨c,d,hc,hd,hm',hw⟩
  have hcl : c < 8 := by
    by_contra! h
    have hp := Nat.pow_le_pow_left h 2
    nlinarith [Nat.mul_le_mul_left (c^2) hd]
  have hdl : d < 54 := by
    have hp := Nat.pow_le_pow_left hc 2
    nlinarith [Nat.mul_le_mul_right d hp]
  exact ruledOut_sound hc hd (covered (c,d) (exhaustive ⟨c,hcl⟩ ⟨d,hdl⟩ ⟨hc,hd,hm'.trans_lt hm⟩)) hw
theorem no_smaller : ¬ ∃ m < 54, AtCost p m := by
  rintro ⟨m,hm,h⟩
  exact lower_bound hm h
end EgyptianCertificates.Record
#print axioms EgyptianCertificates.Record.attained
#print axioms EgyptianCertificates.Record.no_smaller
