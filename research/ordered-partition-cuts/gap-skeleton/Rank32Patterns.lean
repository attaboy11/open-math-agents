import Rank32Sum

/-! Generate exactly the achievable 32-element patterns directly from nine units
of surplus and choices of occupied gaps. The positive compositions are never
enumerated to obtain this list. -/
namespace OrderedPartition.Gaps.Rank32
open CutIncidence Finset

def surplus : Shape → ℕ
  | .last _ => 0
  | .step _ b s => (b.val-1)+surplus s

theorem surplus_data (s : Shape) (hp : s.Positive) :
    solidSum s = solids s + surplus s ∧ solids s ≤ surplus s ∧ gaps s ≤ solids s + 1 := by
  induction s with
  | last b => cases b <;> simp [solidSum,solids,surplus,gaps]
  | step b a s ih =>
    obtain ⟨ha,hps⟩ := hp
    obtain ⟨h1,h2,h3⟩ := ih hps
    have hb := a.property
    cases b <;> simp only [solidSum,solids,surplus,gaps,ite_false,ite_true, Bool.false_eq_true] <;> omega

def endShapes : List Shape := [.last false,.last true]

def prependBoth (j : ℕ) (s : Shape) : List Shape :=
  [.step false ⟨j+2,by omega⟩ s,.step true ⟨j+2,by omega⟩ s]

def generate : ℕ → ℕ → List Shape
  | 0,e => if e=0 then endShapes else []
  | fuel+1,e => if e=0 then endShapes else
      (List.range e).flatMap (fun j => (generate fuel (e-(j+1))).flatMap (prependBoth j))

theorem generate_sound (fuel e : ℕ) (s : Shape) (h : s∈generate fuel e) :
    s.Positive ∧ surplus s=e := by
  induction fuel generalizing e s with
  | zero =>
    by_cases he : e=0
    · subst e; simp [generate,endShapes] at h; rcases h with rfl|rfl <;> exact ⟨trivial,rfl⟩
    · simp [generate,he] at h
  | succ fuel ih =>
    by_cases he : e=0
    · subst e; simp [generate,endShapes] at h; rcases h with rfl|rfl <;> exact ⟨trivial,rfl⟩
    · simp only [generate,he,if_false,List.mem_flatMap] at h
      obtain ⟨j,hj,t,ht,hs⟩ := h
      have hj' := List.mem_range.mp hj
      obtain ⟨hp,hsurp⟩ := ih _ _ ht
      simp [prependBoth] at hs
      rcases hs with rfl|rfl <;> exact ⟨⟨by change 0<j+2; omega,hp⟩,by simp [surplus,hsurp]; omega⟩

theorem generate_complete (s : Shape) (hs : s.Positive) (fuel : ℕ) (hf : solids s ≤ fuel) :
    s∈generate fuel (surplus s) := by
  induction s generalizing fuel with
  | last b => cases fuel <;> cases b <;> simp [generate,surplus,endShapes]
  | step b a t ih =>
    obtain ⟨ha,ht⟩ := hs
    have hne := a.property
    have ha' : 2 ≤ a.val := by omega
    cases fuel with
    | zero => simp [solids] at hf
    | succ fuel =>
      have htl : solids t ≤ fuel := by simp [solids] at hf; omega
      have H := ih ht fuel htl
      have he : a.val - 1 + surplus t ≠ 0 := by omega
      simp only [surplus,generate,he,if_false,List.mem_flatMap]
      refine ⟨a.val-2,List.mem_range.mpr (by omega),t,?_,?_⟩
      · rwa [show a.val-1 + surplus t -(a.val-2 +1) = surplus t by omega]
      · have ea : (⟨(a.val-2)+2,by omega⟩ : Nonunit) = a := Subtype.ext (by change a.val-2+2 = a.val; omega)
        cases b <;> simp [prependBoth,ea]

def patterns : Finset Shape := ((generate 9 9).filter (fun s => decide (0<gaps s))).toFinset

theorem patterns_cover (L : Coarse) : pattern L ∈ patterns := by
  let s := pattern L
  obtain ⟨hp,hu,hq,hn,hk⟩ := pattern_data L s rfl
  obtain ⟨hmain,hsmall,_⟩ := surplus_data s hp
  have he : surplus s=9 := by omega
  have hc := generate_complete s hp 9 (by omega)
  change s∈patterns
  rw [he] at hc
  exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hc,decide_eq_true hq⟩)

private theorem positiveLengths (u q : ℕ) (hq : 0<q) (hle : q≤u) :
    Nonempty (PositiveParts u q) := by
  refine ⟨⟨(u-q+1)::List.replicate (q-1) 1,?_,?_,?_⟩⟩
  · simp
  · simp; omega
  · simp; omega

theorem patterns_realized (s : Shape) (h : s∈patterns) : ∃ L : Coarse, pattern L = s := by
  have hh : s∈generate 9 9 ∧ 0<gaps s := by simpa [patterns] using h
  obtain ⟨hp,he⟩ := generate_sound 9 9 s hh.1
  obtain ⟨hmain,hsmall,hg⟩ := surplus_data s hp
  let u := 23-solids s
  have hk : u+solids s=23 := by dsimp [u]; omega
  have hn : u+solidSum s=32 := by dsimp [u]; omega
  obtain ⟨w⟩ := positiveLengths u (gaps s) hh.2 (by dsimp [u]; omega)
  have result : Nonempty (Fiber s (u+solidSum s) (u+solids s)) := ⟨(fiberEquiv s u hp).symm w⟩
  rw [hn,hk] at result
  obtain ⟨L⟩ := result
  exact ⟨L.val,L.property⟩

theorem all_demand : (∑ L : Coarse, demand scale cap L.val) =
    ∑ s∈patterns, classValue s := total_by_patterns patterns patterns_cover patterns_realized

#print axioms all_demand
end OrderedPartition.Gaps.Rank32
