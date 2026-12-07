import GapCode

/-! Expanding a fixed list of nonunits and occupied gaps is a genuine bijection
on positive compositions of the specified total and length. -/
namespace OrderedPartition.Gaps

def fill : Shape → List ℕ → Code
  | .last false, _ => .last 0
  | .last true, z::_ => .last z
  | .last true, [] => .last 0
  | .step false a s, xs => .step 0 a (fill s xs)
  | .step true a s, z::xs => .step z a (fill s xs)
  | .step true a s, [] => .step 0 a (fill s [])

theorem fill_recover (c : Code) : fill (shape c) (positiveRuns c) = c := by
  induction c with
  | last n => cases n <;> simp [shape,occupied,positiveRuns,fill]
  | step n b c ih => cases n <;> simp [shape,occupied,positiveRuns,fill,ih]

theorem fill_exact (s : Shape) (xs : List ℕ) (hp : ∀ z ∈ xs, 0<z)
    (hl : xs.length = gaps s) :
    shape (fill s xs) = s ∧ positiveRuns (fill s xs) = xs := by
  induction s generalizing xs with
  | last b =>
    cases b
    · have h : xs=[] := List.length_eq_zero_iff.mp (by simpa [gaps] using hl)
      simp [h,fill,shape,occupied,positiveRuns]
    · cases xs with
      | nil => simp [gaps] at hl
      | cons x xs =>
        have hz : 0<x := hp x (by simp)
        have he : xs=[] := List.length_eq_zero_iff.mp (by simpa [gaps] using hl)
        simp [he,fill,shape,occupied,positiveRuns,hz,hz.ne']
  | step b a s ih =>
    cases b
    · have H := ih xs hp (by simpa [gaps] using hl)
      simp [fill,shape,occupied,positiveRuns,H.1,H.2]
    · cases xs with
      | nil => simp [gaps] at hl; omega
      | cons x xs =>
        have hx : 0<x := hp x (by simp)
        have hlen : xs.length=gaps s := by simp only [gaps,List.length_cons,ite_true] at hl; omega
        have H := ih xs (fun z hz => hp z (by simp [hz])) hlen
        simp [fill,shape,occupied,positiveRuns,hx,hx.ne',H.1,H.2]

def Shape.Positive : Shape → Prop
  | .last _ => True
  | .step _ a s => 0<a.val ∧ s.Positive

theorem decode_pos (c : Code) (h : (shape c).Positive) :
    ∀ a ∈ decode c, 0<a := by
  induction c with
  | last n => simp [decode]
  | step n b c ih =>
    obtain ⟨hb,hc⟩ := h
    intro a hmem
    rcases List.mem_append.mp hmem with hones | htail
    · have ha := (List.mem_replicate.mp hones).2
      omega
    · rcases List.mem_cons.mp htail with rfl | ht
      · exact hb
      · exact ih hc a ht

abbrev Fiber (s : Shape) (n k : ℕ) :=
  {L : CutIncidence.PositiveParts n k // shape (encode L.val) = s}

/-- There are exactly as many completions of an occupied-gap pattern as
positive ordered compositions of the number of ones into its occupied gaps. -/
def fiberEquiv (s : Shape) (u : ℕ) (hs : s.Positive) :
    Fiber s (u+solidSum s) (u+solids s) ≃ CutIncidence.PositiveParts u (gaps s) where
  toFun L := by
    refine ⟨positiveRuns (encode L.val.val),runs_pos _,?_,?_⟩
    · have h := decode_length (encode L.val.val)
      rw [decode_encode,L.property,L.val.property.2.2] at h
      omega
    · rw [runs_length,L.property]
  invFun w := by
    let c := fill s w.val
    have H := fill_exact s w.val w.property.1 w.property.2.2
    have hsh := H.1
    have hruns := H.2
    have sp : (shape c).Positive := hsh.symm ▸ hs
    refine ⟨⟨decode c,decode_pos c sp,?_,?_⟩,?_⟩
    · rw [decode_sum,show positiveRuns c = w.val from hruns,show shape c=s from hsh,w.property.2.1]
    · rw [decode_length,show positiveRuns c = w.val from hruns,show shape c=s from hsh,w.property.2.1]
    · rw [encode_decode]; exact hsh
  left_inv L := by
    apply Subtype.ext
    apply Subtype.ext
    change decode (fill s (positiveRuns (encode L.val.val))) = L.val.val
    exact (congrArg (fun t => decode (fill t (positiveRuns (encode L.val.val)))) L.property.symm).trans
      ((congrArg decode (fill_recover (encode L.val.val))).trans (decode_encode L.val.val))
  right_inv w := by
    apply Subtype.ext
    change positiveRuns (encode (decode (fill s w.val))) = w.val
    rw [encode_decode]
    exact (fill_exact s w.val w.property.1 w.property.2.2).2

theorem fiber_card (s : Shape) (u : ℕ) (hs : s.Positive) (hu : 0<u) (hq : 0 < gaps s) :
    Nat.card (Fiber s (u+solidSum s) (u+solids s)) = (u-1).choose (gaps s-1) :=
  (Nat.card_congr (fiberEquiv s u hs)).trans (CutIncidence.card_parts _ _ hu hq)

#print axioms fiberEquiv
#print axioms fiber_card
end OrderedPartition.Gaps
