import High

namespace GapProducts.High

/-- Signs are read in increasing label order, with true for a counterclockwise turn. -/
def HasSigns {n : Nat} (s : Fin n → Fin n → Fin n → Bool) (p : Fin n → ℝ × ℝ) : Prop :=
  ∀ i j k, i < j → j < k → if s i j k then 0 < area (p i) (p j) (p k) else area (p i) (p j) (p k) < 0

def OrderedRealizable {n : Nat} (s : Fin n → Fin n → Fin n → Bool) : Prop :=
  ∃ p : Fin n → ℝ × ℝ, StrictMono (fun i => (p i).1) ∧ HasSigns s p

/-- Any ordered realization extends to any prescribed sign table whose triples
using the last point have a single common sign, provided the other signs match.
Taking the contrapositive transfers a certified obstruction to its restriction. -/
theorem extend_common_last {n : Nat} (s : Fin (n+1) → Fin (n+1) → Fin (n+1) → Bool)
    (positive : Bool)
    (hfinal : ∀ i j : Fin n, i < j → s i.castSucc j.castSucc (Fin.last n) = positive)
    (h : OrderedRealizable (fun i j k : Fin n => s i.castSucc j.castSucc k.castSucc)) :
    OrderedRealizable s := by
  obtain ⟨p,hx,hp⟩ := h
  obtain ⟨q,hq,hturn⟩ := right_extension p hx positive
  refine ⟨Fin.snoc p q, ?_, ?_⟩
  · intro i j hlt
    cases i using Fin.lastCases with
    | last => exact False.elim (not_lt_of_ge j.le_last hlt)
    | cast i =>
      cases j using Fin.lastCases with
      | last => simpa using hq i
      | cast j => simpa using hx (Fin.castSucc_lt_castSucc_iff.mp hlt)
  · intro i j k hij hjk
    cases i using Fin.lastCases with
    | last => exact False.elim (not_lt_of_ge j.le_last hij)
    | cast i =>
      cases j using Fin.lastCases with
      | last => exact False.elim (not_lt_of_ge k.le_last hjk)
      | cast j =>
        cases k using Fin.lastCases with
        | last =>
          have hij' := Fin.castSucc_lt_castSucc_iff.mp hij
          simpa only [Fin.snoc_castSucc, Fin.snoc_last, hfinal i j hij'] using hturn i j hij'
        | cast k =>
          simpa only [Fin.snoc_castSucc] using hp i j k
            (Fin.castSucc_lt_castSucc_iff.mp hij) (Fin.castSucc_lt_castSucc_iff.mp hjk)

theorem forbidden_restriction {n : Nat} (s : Fin (n+1) → Fin (n+1) → Fin (n+1) → Bool)
    (positive : Bool)
    (hfinal : ∀ i j : Fin n, i < j → s i.castSucc j.castSucc (Fin.last n) = positive)
    (h : ¬OrderedRealizable s) :
    ¬ OrderedRealizable (fun i j k : Fin n => s i.castSucc j.castSucc k.castSucc) :=
  fun hold => h (extend_common_last s positive hfinal hold)

end GapProducts.High
