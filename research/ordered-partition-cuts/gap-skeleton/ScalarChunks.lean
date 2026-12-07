import Rank32Count

/-! Trusted glue to combine independently checked bounded scalar batches. -/
namespace OrderedPartition.Gaps.Rank32

def chunkValue (i n : ℕ) : ℚ :=
  (((occupiedPatterns.drop i).take n).map classValue).sum

def suffixValue (i : ℕ) : ℚ :=
  ((occupiedPatterns.drop i).map classValue).sum

private theorem slice_decompose (f : α → ℚ) (l : List α) (i n : ℕ) :
    ((l.drop i).map f).sum =
      (((l.drop i).take n).map f).sum + ((l.drop (i+n)).map f).sum := by
  have H := congrArg (fun xs : List α => (xs.map f).sum) (List.take_append_drop n (l.drop i))
  simpa only [List.map_append,List.sum_append,List.drop_drop,Nat.add_comm n i] using H.symm

theorem chunk_join (i n : ℕ) (a b z : ℚ)
    (hpiece : chunkValue i n = a) (htail : suffixValue (i+n) = b) (harith : a+b=z) :
    suffixValue i=z :=
  (slice_decompose classValue occupiedPatterns i n).trans ((congrArg₂ (· + ·) hpiece htail).trans harith)

theorem suffix_end : suffixValue 25988=0 := by
  unfold suffixValue
  rw [←pattern_count,List.drop_length]
  rfl

theorem close_total (z : ℚ) (h : suffixValue 0=z) :
    (∑ L : Coarse, demand scale cap L.val)=z := by
  rw [demand_list]
  simpa only [suffixValue,List.drop_zero] using h

#print axioms chunk_join
#print axioms close_total
end OrderedPartition.Gaps.Rank32
