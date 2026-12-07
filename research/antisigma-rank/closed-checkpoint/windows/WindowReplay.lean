import WindowNumeric
import WindowSlices
namespace WindowNumeric
open AntisigmaPacked.WindowSlices

theorem good_of_test {s b l : ℕ} (h : test s b l=true) : Good s b l := by
  simp only [test, Bool.and_eq_true, beq_iff_eq] at h
  exact good_four _ _ _ h.1.1.1 h.1.1.2 h.1.2 h.2
#print axioms good_of_test
end WindowNumeric
