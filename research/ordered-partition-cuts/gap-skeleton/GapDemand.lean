import GapScores

/-! A single completed skeleton accounts for its true clipped demand on all
native positive compositions, including the multiplicity and all split ratios. -/
namespace OrderedPartition.Gaps
open OrderedPartition.GapLocality

def compressedRatios (s : Shape) (u : ℕ) : List ℚ :=
  contextRatios ((u-gaps s) • pairScore 1 1 + pathCost pairScore 0 (representative s))
    (contexts 0 (representative s))

def compressedWeight (scale : ℚ) (s : Shape) : ℚ := scale / shapeDen s

theorem fiber_signature (scale : ℚ) (hscale : scale ≠ 0) (s : Shape) (u : ℕ)
    (L : Fiber s (u+solidSum s) (u+solids s)) :
    weight scale L.val.val = compressedWeight scale s ∧
    splitRatios scale [] L.val.val = compressedRatios s u := by
  let c := encode L.val.val
  have hsh : shape c=s := L.property
  have hex : decode c = L.val.val := decode_encode _
  have hr : (positiveRuns c).sum=u := by
    have h := decode_length c
    rw [hex,L.val.property.2.2,hsh] at h
    omega
  have hred : redundant c = u-gaps s := by
    have h := redundant_count c
    rw [hsh,hr] at h
    omega
  constructor
  · have hd := denominator_compress c
    rw [hex,hsh] at hd
    simp only [weight,compressedWeight,hd]
  · rw [splits_eq scale hscale [] L.val.val (by simpa using L.val.property.1)]
    have hco := path_compress pairScore c 0
    have hct := contexts_compress c 0
    rw [hex,hred,hsh] at hco
    rw [hex,hsh] at hct
    simpa only [List.nil_append,preceding,hco,hct,compressedRatios]

def demand (scale mu : ℚ) (L : List ℕ) : ℚ :=
  min (weight scale L) (mu*(weight scale L*(splitRatios scale [] L).sum))

def patternDemand (scale mu : ℚ) (s : Shape) (u : ℕ) : ℚ :=
  min (compressedWeight scale s) (mu*(compressedWeight scale s*(compressedRatios s u).sum))

theorem demand_of_fiber (scale mu : ℚ) (hscale : scale ≠ 0) (s : Shape) (u : ℕ)
    (L : Fiber s (u+solidSum s) (u+solids s)) :
    demand scale mu L.val.val = patternDemand scale mu s u := by
  obtain ⟨hw,hr⟩ := fiber_signature scale hscale s u L
  simp only [demand,patternDemand,hw,hr]

theorem fiber_demand_sum (scale mu : ℚ) (hscale : scale≠0) (s : Shape) (u : ℕ)
    (hs : s.Positive) (hu : 0<u) (hq : 0<gaps s)
    [Fintype (Fiber s (u+solidSum s) (u+solids s))] :
    (∑ L : Fiber s (u+solidSum s) (u+solids s), demand scale mu L.val.val) =
      ((u-1).choose (gaps s-1) : ℚ) * patternDemand scale mu s u := by
  classical
  simp_rw [demand_of_fiber scale mu hscale s u]
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card,
    fiber_card s u hs hu hq]

#print axioms fiber_signature
#print axioms fiber_demand_sum
end OrderedPartition.Gaps
