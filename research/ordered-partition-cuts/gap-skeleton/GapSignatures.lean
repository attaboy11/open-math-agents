import GapFibers
import GapLocality
import MergeWeight

/-! Every completion of a pattern has the same weight, adjacent-pair score,
and ordered list of neighborhoods where a nonunit part can be split. -/
namespace OrderedPartition.Gaps
open OrderedPartition.GapLocality

def representative : Shape → List ℕ
  | .last false => []
  | .last true => [1]
  | .step false b s => b.val :: representative s
  | .step true b s => 1 :: b.val :: representative s

def redundant : Code → ℕ
  | .last n => n-1
  | .step n _ c => (n-1) + redundant c

theorem redundant_count (b : Code) :
    redundant b + gaps (shape b) = (positiveRuns b).sum := by
  induction b with
  | last n => cases n <;> simp [redundant,gaps,shape,occupied,positiveRuns]
  | step n a b ih => cases n <;> simp [redundant,gaps,shape,occupied,positiveRuns] <;> omega

theorem path_compress {A : Type*} [AddCommMonoid A] (cost : ℕ → ℕ → A) (b : Code) (prior : ℕ) :
    pathCost cost prior (decode b) =
      redundant b • cost 1 1 + pathCost cost prior (representative (shape b)) := by
  induction b generalizing prior with
  | last n =>
    cases n with
    | zero => simp [decode,shape,occupied,representative,redundant]
    | succ n =>
      simpa [decode,shape,occupied,representative,redundant] using
        contract_run cost prior n [] []
  | step n a b ih =>
    cases n with
    | zero =>
      simp only [decode, List.replicate_zero,List.nil_append,shape,occupied,
        decide_false, Nat.lt_irrefl,representative,redundant,Nat.zero_sub,Nat.zero_add,pathCost]
      rw [ih]; ac_rfl
    | succ n =>
      calc
        _ = n • cost 1 1 + pathCost cost prior (1::a.val::decode b) := by
          simpa only [decode,List.nil_append] using contract_run cost prior n [] (a.val::decode b)
        _ = _ := by
          simp [pathCost,ih,shape,occupied,representative,redundant,add_nsmul]
          ac_rfl

def shapeDen : Shape → ℕ
  | .last _ => 1
  | .step _ b s => b.val.factorial * shapeDen s

theorem denominator_compress (c : Code) : denominator (decode c) = shapeDen (shape c) := by
  induction c with
  | last n => simp [denominator,decode,shape,shapeDen]
  | step n a c ih =>
    simp only [denominator] at ih
    simp [denominator,decode,shape,shapeDen,ih]

/-- The immediate prior and following parts are sufficient to update the
pair sum on splitting the middle part. Unit parts cannot split. -/
def contexts (prior : ℕ) : List ℕ → List (ℕ × ℕ × ℕ)
  | [] => []
  | b::bs => if b = 1 then contexts b bs else (prior, b, following bs)::contexts b bs

theorem contexts_ones (n prior : ℕ) (rest : List ℕ) :
    contexts prior (List.replicate (n+1) 1 ++ rest) = contexts 1 rest := by
  induction n generalizing prior with
  | zero => simp [contexts]
  | succ n ih => simpa only [List.replicate_succ,List.cons_append,contexts,if_true] using ih 1

theorem first_compress (c : Code) : following (decode c) = following (representative (shape c)) := by
  cases c with
  | last n => cases n <;> simp [decode,shape,representative,occupied,following,List.replicate_succ]
  | step n a c => cases n <;> simp [decode,shape,representative,occupied,following,List.replicate_succ]

theorem contexts_compress (c : Code) (prior : ℕ) :
    contexts prior (decode c) = contexts prior (representative (shape c)) := by
  induction c generalizing prior with
  | last n =>
    cases n with
    | zero => rfl
    | succ n => simpa [decode,shape,occupied,representative,contexts] using
        contexts_ones n prior []
  | step n a c ih =>
    cases n with
    | zero => simp [decode,shape,occupied,representative,contexts,a.property,first_compress,ih]
    | succ n =>
      rw [decode,contexts_ones]
      simp [shape,occupied,representative,contexts,a.property,first_compress,ih]

#print axioms path_compress
#print axioms denominator_compress
#print axioms contexts_compress
end OrderedPartition.Gaps
