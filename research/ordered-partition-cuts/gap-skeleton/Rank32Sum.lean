import Rank32Examples

/-! The entire clipped-demand sum at (32,23) is a sum over the realized
patterns. A candidate list may be supplied independently of the raw cut masks. -/
noncomputable section
namespace OrderedPartition.Gaps.Rank32
open Finset CutIncidence

abbrev Coarse := PositiveParts 32 23

def pattern (L : Coarse) := shape (encode L.val)

private theorem positive_of_decode (c : Code) (h : ∀ z∈decode c,0<z) : (shape c).Positive := by
  induction c with
  | last n => trivial
  | step n b c ih =>
    constructor
    · exact h b.val (List.mem_append_right _ (by simp))
    · exact ih (fun z hz => h z (List.mem_append_right _ (List.mem_cons_of_mem _ hz)))

private theorem two_solids_le (s : Shape) (hp : s.Positive) : 2 * solids s ≤ solidSum s := by
  induction s with
  | last b => simp [solids,solidSum]
  | step t a s ih =>
    obtain ⟨ha,hs⟩ := hp
    have hb := a.property
    have H := ih hs
    simp only [solids,solidSum]
    omega

theorem pattern_data (L : Coarse) (s : Shape) (he : pattern L=s) :
    s.Positive ∧ 0 < 23-solids s ∧ 0<gaps s ∧
      32=(23-solids s)+solidSum s ∧ 23=(23-solids s)+solids s := by
  subst s
  let c := encode L.val
  have hdec : decode c=L.val := decode_encode _
  have hpos := positive_of_decode c (by rw [hdec]; exact L.property.1)
  have hd := decode_length c
  have hsum := decode_sum c
  rw [hdec,L.property.2.2] at hd
  rw [hdec,L.property.2.1] at hsum
  have ht := two_solids_le _ hpos
  have hgap : 0 < gaps (shape c) := by
    by_contra! h
    have e : positiveRuns c=[] := List.length_eq_zero_iff.mp (by rw [runs_length]; omega)
    rw [e,List.sum_nil] at hd hsum
    omega
  change (shape c).Positive ∧ _
  exact ⟨hpos,by change 0<23-solids (shape c); omega,hgap,
    by change 32=(23-solids (shape c))+solidSum (shape c); omega,
    by change 23=(23-solids (shape c))+solids (shape c); omega⟩

private theorem fiber_at (s : Shape) (n k u : ℕ) (hs : s.Positive) (hu : 0<u) (hq : 0<gaps s)
    (hn : n=u+solidSum s) (hk : k=u+solids s) [Fintype (Fiber s n k)] :
    (∑ L : Fiber s n k, demand scale cap L.val.val) =
    ((u-1).choose (gaps s-1) : ℚ)*patternDemand scale cap s u := by
  subst n
  subst k
  exact fiber_demand_sum scale cap (by decide) s u hs hu hq

def classValue (s : Shape) : ℚ :=
  let u := 23 - solids s
  ((u-1).choose (gaps s-1) : ℚ)*patternDemand scale cap s u

noncomputable instance coarseFintype : Fintype Coarse :=
  Fintype.ofEquiv _ (levelEquiv 32 23 (by decide) (by decide)).symm

private theorem grouped {V S : Type*} [Fintype V] [DecidableEq S]
    (g : V → S) (f : V → ℚ) (p : Finset S) (v : S → ℚ)
    (hcover : ∀ x, g x ∈ p)
    (hv : ∀ s ∈ p, (∑ x : {x : V // g x=s}, f x.val) = v s) :
    (∑ x, f x) = ∑ s∈p, v s := by
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := p) (g := g) (fun i _ => hcover i) f]
  apply sum_congr rfl
  intro s hs
  exact (sum_subtype _ (fun _ => by simp) f).trans (hv s hs)

theorem total_by_patterns (patterns : Finset Shape)
    (cover : ∀ L : Coarse, pattern L ∈ patterns)
    (realized : ∀ s ∈ patterns, ∃ L : Coarse, pattern L = s) :
    (∑ L : Coarse, demand scale cap L.val) = ∑ s∈patterns, classValue s := by
  apply grouped pattern (fun L => demand scale cap L.val) patterns classValue cover
  intro s hs
  obtain ⟨L,hL⟩ := realized s hs
  obtain ⟨hp,hu,hq,hn,hk⟩ := pattern_data L s hL
  exact @fiber_at s 32 23 (23-solids s) hp hu hq hn hk
    (inferInstanceAs (Fintype {L : Coarse // pattern L=s}))

#print axioms total_by_patterns
end OrderedPartition.Gaps.Rank32
