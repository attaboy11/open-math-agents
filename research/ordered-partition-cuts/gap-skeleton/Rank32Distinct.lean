import Rank32Patterns

namespace OrderedPartition.Gaps.Rank32

def outerKey : Shape → ℕ
  | .last _ => 0
  | .step _ b _ => b.val-2

def innerKey : Shape → Shape
  | .last t => .last t
  | .step _ _ s => s

private theorem key_prepend (j : ℕ) (s t : Shape) (h : t∈prependBoth j s) :
    outerKey t=j ∧ innerKey t=s := by
  simp [prependBoth] at h
  rcases h with rfl|rfl <;> simp [outerKey,innerKey]

private theorem distinct_expand {A B : Type*} (l : List A) (f : A → List B) (key : B → A)
    (hd : l.Nodup) (hi : ∀ x∈l, (f x).Nodup)
    (hf : ∀ x∈l, ∀ y∈f x, key y=x) :
    (l.flatMap f).Nodup := by
  refine List.nodup_flatMap.mpr ⟨hi,?_⟩
  apply hd.imp_of_mem
  intro a b ha hb hab y hya hyb
  exact hab ((hf a ha y hya).symm.trans (hf b hb y hyb))

theorem generate_distinct (fuel e : ℕ) : (generate fuel e).Nodup := by
  induction fuel generalizing e with
  | zero => by_cases he : e=0 <;> simp [generate,he,endShapes]
  | succ fuel ih =>
    by_cases he : e=0
    · simp [generate,he,endShapes]
    · simp only [generate,he,if_false]
      apply distinct_expand _ _ outerKey List.nodup_range
      · intro j hj
        apply distinct_expand _ _ innerKey (ih _)
        · intro t _; simp [prependBoth]
        · intro t _ s hs; exact (key_prepend _ _ _ hs).2
      · intro j _ s h
        obtain ⟨t,_,ht⟩ := List.mem_flatMap.mp h
        exact (key_prepend _ _ _ ht).1

def occupiedPatterns : List Shape :=
  (generate 9 9).filter (fun s => decide (0<gaps s))

theorem occupied_distinct : occupiedPatterns.Nodup := (generate_distinct 9 9).filter _

/-- This equality can be split into batches directly on the generator.
No quadratic conversion of a list to a finset is required when computing. -/
theorem demand_list : (∑ L : Coarse, demand scale cap L.val) =
    (occupiedPatterns.map classValue).sum := by
  rw [all_demand]
  exact List.sum_toFinset classValue occupied_distinct

#print axioms generate_distinct
#print axioms demand_list
end OrderedPartition.Gaps.Rank32
