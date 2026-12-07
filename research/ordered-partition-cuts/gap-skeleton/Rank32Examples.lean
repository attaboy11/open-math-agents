import GapDemand

/-! One exact 715-member capped class and one 21-member clipped class of the
32-element 23-block problem, checked without enumerating their members. -/
namespace OrderedPartition.Gaps.Rank32

def cap : ℚ := 110523711088219292/110339065093984667
def scale : ℚ := 7257600

def separatedTwos : ℕ → Shape
  | 0 => .last true
  | n+1 => .step true ⟨2,by decide⟩ (separatedTwos n)

theorem separated_pos (r : ℕ) : (separatedTwos r).Positive := by
  induction r with
  | zero => trivial
  | succ _ ih => exact ⟨by decide,ih⟩

theorem separated_count : Nat.card (Fiber (separatedTwos 9) 32 23) = 715 :=
  (fiber_card (separatedTwos 9) 14 (separated_pos _) (by decide) (by decide)).trans (by decide)

theorem separated_ratios (L : Fiber (separatedTwos 9) 32 23) :
    splitRatios scale [] L.val.val = List.replicate 9 (6/53 : ℚ) :=
  (fiber_signature scale (by decide) (separatedTwos 9) 14 L).2.trans (by decide +kernel)

theorem separated_demand (L : Fiber (separatedTwos 9) 32 23) :
    demand scale cap L.val.val = 14175 :=
  (demand_of_fiber scale cap (by decide) (separatedTwos 9) 14 L).trans (by decide +kernel)

theorem separated_total [inst : Fintype (Fiber (separatedTwos 9) 32 23)] :
    (∑ L : Fiber (separatedTwos 9) 32 23, demand scale cap L.val.val) = 10135125 :=
  (@fiber_demand_sum scale cap (by decide) (separatedTwos 9) 14 (separated_pos _)
    (by decide) (by decide) inst).trans (by decide +kernel)

def interiorTen : Shape := .step true ⟨10,by decide⟩ (.last true)

theorem interior_count : Nat.card (Fiber interiorTen 32 23)=21 :=
  (fiber_card interiorTen 22 ⟨by decide,trivial⟩ (by decide) (by decide)).trans (by decide)

theorem interior_demand (L : Fiber interiorTen 32 23) : demand scale cap L.val.val =
    212650620419745841637571864176/123336710424163534712397667495 :=
  (demand_of_fiber scale cap (by decide) interiorTen 22 L).trans (by decide +kernel)

#print axioms separated_count
#print axioms separated_ratios
#print axioms separated_demand
#print axioms separated_total
#print axioms interior_count
#print axioms interior_demand
end OrderedPartition.Gaps.Rank32
