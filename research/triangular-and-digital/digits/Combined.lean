import Previous
import Lift
import Nines

namespace ReducedDigits
open OMA.S_oeis_a217157

def Good (n : ℕ) : Prop := ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (n ^ k)
def Remaining (n : ℕ) : Prop :=
  (n%2048000 = 464895 ∧ n/2048000%50000 ∈ ([15536,20536,40536,45536] : List ℕ)) ∨
  (n%2048000 = 1488895 ∧ n/2048000%50000 ∈ ([18723,24973,26473,32473,43723,44973] : List ℕ))

theorem outsideTen (n : ℕ) (hn : 2 < n)
    (hm : n % 2048000 ∈ ([1552895,464895,1488895] : List ℕ)) (h : ¬Remaining n) : Good n := by
  -- The earlier proof is uniform in the target. Its two auxiliary conditions
  -- can also be applied pointwise, as shown by PreviousDigits.point.
  apply PreviousDigits.point n hn hm
  · intro z he hz
    apply DigitsLift.extra464895
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz ⊢
    unfold Remaining at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    omega
  · intro z he hz
    apply DigitsLift.extra1488895
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz ⊢
    unfold Remaining at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    omega

theorem equivalent :
    (∀ n : ℕ, 2 < n → n % 2048000 ∈ ([1552895,464895,1488895] : List ℕ) → Good n) ↔
    (∀ n : ℕ, Remaining n → Good n) := by
  constructor
  · intro h n rem
    unfold Remaining at rem
    apply h n (by omega)
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega
  · intro h n hn hm
    by_cases r : Remaining n
    · exact h n r
    exact outsideTen n hn hm r

#print axioms outsideTen
#print axioms equivalent
#print axioms Nines.classification
#print axioms Nines.sixteenth
end ReducedDigits
