import Mathlib

/-! Interior boundaries of positive compositions and the operation of merging adjacent parts. -/
namespace CutIncidence

/-- All boundaries, including both endpoints, starting at coordinate `s`. -/
def boundaries (s : ℕ) : List ℕ → Finset ℕ
  | [] => {s}
  | a :: l => insert s (boundaries (s+a) l)

/-- Strictly interior partial sums, expressed as coordinates in the total interval. -/
def cuts (L : List ℕ) : Finset ℕ := ((boundaries 0 L).erase 0).erase L.sum

private theorem start_mem (s : ℕ) (L : List ℕ) : s ∈ boundaries s L := by
  cases L <;> simp [boundaries]

private theorem end_mem (s : ℕ) (L : List ℕ) : s+L.sum ∈ boundaries s L := by
  induction L generalizing s with
  | nil => simp [boundaries]
  | cons a L ih => exact Finset.mem_insert_of_mem (by simpa [List.sum_cons, Nat.add_assoc] using ih (s+a))

private theorem lower {x s : ℕ} {L : List ℕ} (h : x ∈ boundaries s L) : s ≤ x := by
  induction L generalizing s with
  | nil => simpa [boundaries] using le_of_eq ((Finset.mem_singleton.mp h).symm)
  | cons a L ih =>
    rcases Finset.mem_insert.mp h with h | h
    · omega
    · exact le_trans (Nat.le_add_right ..) (ih h)

private theorem locate {c s : ℕ} {A : List ℕ} (hm : c ∈ boundaries s A)
    (hs : c ≠ s) (he : c ≠ s+A.sum) :
    ∃ (L R : List ℕ) (a b : ℕ), A = L ++ a :: b :: R ∧ c = s + L.sum + a := by
  induction A generalizing s with
  | nil => exact (hs (Finset.mem_singleton.mp hm)).elim
  | cons x A ih =>
    have ht := (Finset.mem_insert.mp hm).resolve_left hs
    by_cases hc : c=s+x
    · cases A with
      | nil => simp_all
      | cons y A => exact ⟨[], A, x, y, rfl, by simpa using hc⟩
    · obtain ⟨L,R,a,b,hr,hc'⟩ := ih ht hc (by simpa [Nat.add_assoc] using he)
      exact ⟨x::L,R,a,b,by simp [hr], by simpa [Nat.add_assoc] using hc'⟩

private theorem bounds_injective {s : ℕ} {A B : List ℕ}
    (hA : ∀ a ∈ A, 0<a) (hB : ∀ b ∈ B, 0<b)
    (eqb : boundaries s A = boundaries s B) : A=B := by
  induction A generalizing B s with
  | nil =>
    cases B with
    | nil => rfl
    | cons b B =>
      have h : s+b ∈ boundaries s (b::B) := Finset.mem_insert_of_mem (start_mem _ _)
      rw [← eqb] at h
      have he := Finset.mem_singleton.mp h
      have hb := hB b (by simp)
      omega
  | cons a A ih =>
    have ha := hA a (by simp)
    cases B with
    | nil =>
      have h : s+a ∈ boundaries s (a::A) := Finset.mem_insert_of_mem (start_mem _ _)
      rw [eqb] at h
      have he := Finset.mem_singleton.mp h
      omega
    | cons b B =>
      have hb := hB b (by simp)
      have tail : boundaries (s+a) A = boundaries (s+b) B := by
        ext x
        by_cases h : x = s
        · subst x
          constructor <;> intro hx <;> have hbound := lower hx <;> omega
        · simpa [boundaries, h] using (Finset.ext_iff.mp eqb x)
      have h₁ : s+a ≤ s+b := lower (tail ▸ start_mem (s+b) B)
      have h₂ : s+b ≤ s+a := lower (tail ▸ start_mem (s+a) A)
      have he : a=b := by omega
      subst b
      congr 1
      exact ih (fun t h => hA t (by simp [h])) (fun t h => hB t (by simp [h])) tail

/-- For fixed total and positive parts, all partial sums recover the ordered list. -/
theorem cuts_injective {A B : List ℕ} (hA : ∀ a ∈ A, 0<a) (hB : ∀ b ∈ B, 0<b)
    (ht : A.sum=B.sum) (h : cuts A=cuts B) : A=B := by
  apply bounds_injective (s:=0) hA hB
  ext x
  by_cases h0 : x=0
  · subst x; simp [start_mem]
  by_cases he : x=A.sum
  · subst x
    exact iff_of_true (by simpa using end_mem 0 A) (by simpa [ht] using end_mem 0 B)
  · have he' : x ≠ B.sum := ht ▸ he
    simpa [cuts, he, he', h0] using Finset.ext_iff.mp h x

private theorem bounds_merge (s : ℕ) (L R : List ℕ) (a b : ℕ) :
    boundaries s (L ++ a :: b :: R) =
      insert (s+L.sum+a) (boundaries s (L ++ (a+b)::R)) := by
  induction L generalizing s with
  | nil => simp [boundaries, Finset.insert_comm, Nat.add_assoc]
  | cons x L ih =>
    simp only [List.cons_append, List.sum_cons, boundaries, ih, Nat.add_assoc]
    exact Finset.insert_comm ..

private theorem lost_boundary (s : ℕ) (L R : List ℕ) (a b : ℕ) (ha : 0<a) (hb : 0<b) :
    s+L.sum+a ∉ boundaries s (L ++ (a+b)::R) := by
  induction L generalizing s with
  | nil =>
    simp only [List.nil_append, List.sum_nil, Nat.add_zero, boundaries, Finset.mem_insert]
    rintro (h|h)
    · omega
    · have hh := lower h; omega
  | cons x L ih =>
    simp only [List.cons_append, List.sum_cons, boundaries, Finset.mem_insert]
    rintro (h|h)
    · omega
    · exact ih (s+x) (by simpa [Nat.add_assoc] using h)

private theorem merged_cuts (L R : List ℕ) (a b : ℕ) (ha : 0<a) (hb : 0<b) :
    L.sum+a ∈ cuts (L ++ a :: b :: R) ∧
      cuts (L ++ (a+b)::R) = (cuts (L ++ a :: b :: R)).erase (L.sum+a) := by
  have eqb := bounds_merge 0 L R a b
  have hnot := lost_boundary 0 L R a b ha hb
  simp only [Nat.zero_add] at eqb hnot
  have htotal : (L ++ a :: b :: R).sum = (L ++ (a+b)::R).sum := by simp [Nat.add_assoc]
  have hin : L.sum+a≠(L ++ (a+b)::R).sum := by simp only [List.sum_append, List.sum_cons]; omega
  constructor
  · exact Finset.mem_erase.mpr ⟨htotal ▸ hin, Finset.mem_erase.mpr ⟨by omega, eqb ▸ Finset.mem_insert_self ..⟩⟩
  · ext x
    by_cases hx : x=L.sum+a
    · subst x; simp [cuts,hnot]
    · simp [cuts,eqb,htotal,hx]

/-- Erasing a single interior coordinate is exactly the operation of merging two adjacent parts. -/
theorem merge_iff_cut (A B : List ℕ) (hA : ∀ a ∈ A, 0<a) (hB : ∀ b ∈ B, 0<b)
    (ht : A.sum=B.sum) :
    (∃ (L R : List ℕ) (a b : ℕ), A=L++a::b::R ∧ B=L++(a+b)::R) ↔
      ∃ c ∈ cuts A, cuts B=(cuts A).erase c := by
  constructor
  · rintro ⟨L,R,a,b,rfl,rfl⟩
    exact ⟨_,merged_cuts L R a b (hA a (by simp)) (hA b (by simp))⟩
  · rintro ⟨c,hc,hcut⟩
    obtain ⟨he,hs,hm⟩ := (show c ≠ A.sum ∧ c ≠ 0 ∧ c ∈ boundaries 0 A by simpa [cuts] using hc)
    obtain ⟨L,R,a,b,rfl,rfl⟩ := locate hm hs (by simpa using he)
    have ha := hA a (by simp)
    have hb := hA b (by simp)
    refine ⟨L,R,a,b,rfl,cuts_injective hB ?_ ?_ ?_⟩
    · intro x hx
      simp only [List.mem_append,List.mem_cons] at hx
      rcases hx with hl | he | hr
      · exact hA x (by simp [hl])
      · omega
      · exact hA x (by simp [hr])
    · simpa [Nat.add_assoc] using ht.symm
    · simp only [Nat.zero_add] at hcut
      exact hcut.trans (merged_cuts L R a b ha hb).2.symm

end CutIncidence
