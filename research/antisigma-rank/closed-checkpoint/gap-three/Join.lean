import GapThree
namespace AntisigmaSearch.SparseGap
theorem join {a l r : ℕ} (one : NoGap a l) (two : NoGap (a+l) r) : NoGap a (l+r) := by
  intro t tag
  dsimp only
  intro ok
  by_cases lt : t.val < l
  · exact one ⟨t.val,lt⟩ tag ok
  · have bound : t.val-l < r := by omega
    have eq : (a+l)+(t.val-l)=a+t.val := by omega
    have use := two ⟨t.val-l,bound⟩ tag
    dsimp only at use
    simpa only [eq] using use (by simpa only [eq] using ok)
end AntisigmaSearch.SparseGap
