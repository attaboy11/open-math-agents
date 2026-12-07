import Rank32Distinct

namespace OrderedPartition.Gaps.Rank32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 150000 in
theorem pattern_count : occupiedPatterns.length = 25988 := by decide +kernel

theorem distinct_count : patterns.card = 25988 :=
  (List.toFinset_card_of_nodup occupied_distinct).trans pattern_count

#print axioms distinct_count
end OrderedPartition.Gaps.Rank32
