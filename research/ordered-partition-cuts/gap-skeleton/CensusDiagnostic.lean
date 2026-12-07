import Rank32Distinct
open OrderedPartition.Gaps.Rank32
#eval (occupiedPatterns.map classValue).sum
#eval ((occupiedPatterns.take 8).map classValue).sum
