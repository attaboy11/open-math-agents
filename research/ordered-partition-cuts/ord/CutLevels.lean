import CutIncidence

/-! Every subset of the interior of a finite interval gives one positive composition. -/
namespace CutIncidence

private theorem mem_start (s : ℕ) (L : List ℕ) : s ∈ boundaries s L := by
  cases L <;> simp [boundaries]

private theorem mem_end (s : ℕ) (L : List ℕ) : s+L.sum ∈ boundaries s L := by
  induction L generalizing s with
  | nil => simp [boundaries]
  | cons a L ih => exact Finset.mem_insert_of_mem (by simpa [Nat.add_assoc] using ih (s+a))

private theorem bounds_range {x s : ℕ} {L : List ℕ} (h : x ∈ boundaries s L) : s ≤ x ∧ x ≤ s+L.sum := by
  induction L generalizing s with
  | nil => simp [boundaries] at h; simp [h]
  | cons a L ih =>
    rcases Finset.mem_insert.mp h with rfl | h
    · simp
    · obtain ⟨hlo,hhi⟩ := ih h
      simp only [List.sum_cons]
      omega

theorem cuts_range {L : List ℕ} {c : ℕ} (hc : c ∈ cuts L) : 0 < c ∧ c < L.sum := by
  rcases Finset.mem_erase.mp hc with ⟨he,hc⟩
  rcases Finset.mem_erase.mp hc with ⟨hs,hc⟩
  have := bounds_range hc
  omega

private theorem card_bounds (s : ℕ) (L : List ℕ) (hp : ∀ x ∈ L, 0<x) :
    (boundaries s L).card = L.length+1 := by
  induction L generalizing s with
  | nil => simp [boundaries]
  | cons a L ih =>
    have ha := hp a (by simp)
    have hnot : s ∉ boundaries (s+a) L := by intro hm; have := (bounds_range hm).1; omega
    rw [boundaries, Finset.card_insert_of_notMem hnot, ih _ (fun x hx => hp x (by simp [hx]))]
    rfl

theorem card_cuts (L : List ℕ) (hp : ∀ x ∈ L, 0<x) : (cuts L).card = L.length-1 := by
  cases L with
  | nil => simp [cuts,boundaries]
  | cons a L =>
    have ha := hp a (by simp)
    have he : (a::L).sum ∈ (boundaries 0 (a::L)).erase 0 := by
      apply Finset.mem_erase.mpr
      exact ⟨by simp only [List.sum_cons]; omega, by simpa using mem_end 0 (a::L)⟩
    rw [cuts, Finset.card_erase_of_mem he, Finset.card_erase_of_mem (mem_start 0 (a::L)), card_bounds _ _ hp]
    omega

private theorem bounds_append_singleton (s : ℕ) (L : List ℕ) (d : ℕ) :
    boundaries s (L++[d]) = insert (s+L.sum+d) (boundaries s L) := by
  induction L generalizing s with
  | nil => ext x; simp [boundaries,or_comm]
  | cons x L ih =>
    simp only [List.cons_append, boundaries, ih, List.sum_cons, Nat.add_assoc]
    exact Finset.insert_comm ..

private theorem cuts_snoc (L : List ℕ) (d : ℕ) (hL : 0<L.sum) (hd : 0<d) :
    cuts (L++[d]) = insert L.sum (cuts L) := by
  ext x
  have he : L.sum ∈ boundaries 0 L := by simpa using mem_end 0 L
  by_cases hx : x=L.sum
  · subst x
    simp [cuts,bounds_append_singleton,he,show L.sum≠0 by omega,hd.ne']
  by_cases hn : x=L.sum+d
  · subst x
    have hnot : L.sum+d ∉ boundaries 0 L := by intro h; have := (bounds_range h).2; omega
    simp [cuts,bounds_append_singleton,hnot,hd.ne']
  · simp [cuts,bounds_append_singleton,hx,hn]

/-- The inverse construction successively appends the length after the largest remaining cut. -/
theorem exists_parts_of_cuts (n : ℕ) (S : Finset ℕ) (hS : ∀ c ∈ S, 0<c ∧ c<n) :
    ∃ L : List ℕ, (∀ x ∈ L, 0<x) ∧ L.sum=n ∧ cuts L=S := by
  induction n using Nat.strong_induction_on generalizing S with
  | h n ih =>
    by_cases h : S.Nonempty
    · let c := S.max' h
      have hc : c ∈ S := Finset.max'_mem S h
      obtain ⟨hc0,hcn⟩ := hS c hc
      have hT (t : ℕ) (ht : t ∈ S.erase c) : 0<t ∧ t<c := by
        obtain ⟨hne,hm⟩ := Finset.mem_erase.mp ht
        have hle : t ≤ c := Finset.le_max' S t hm
        exact ⟨(hS _ hm).1, by omega⟩
      obtain ⟨L,hL,hs,hcuts⟩ := ih c hcn (S.erase c) hT
      refine ⟨L++[n-c],?_,?_,?_⟩
      · intro t ht
        rcases List.mem_append.mp ht with ht|ht
        · exact hL t ht
        · simp only [List.mem_singleton] at ht; omega
      · simp [hs]; omega
      · rw [cuts_snoc _ _ (by omega) (by omega),hs,hcuts, Finset.insert_erase hc]
    · have he := Finset.not_nonempty_iff_eq_empty.mp h
      subst S
      cases n with
      | zero => exact ⟨[], by simp, rfl, by simp [cuts,boundaries]⟩
      | succ n => exact ⟨[n+1], by simp, by simp, by simp [cuts,boundaries]⟩

theorem exists_unique_parts_of_cuts (n : ℕ) (S : Finset ℕ) (hS : ∀ c ∈ S, 0<c ∧ c<n) :
    ∃! L : List ℕ, (∀ x ∈ L, 0<x) ∧ L.sum=n ∧ cuts L=S := by
  obtain ⟨L,hL,hs,hc⟩ := exists_parts_of_cuts n S hS
  refine ⟨L,⟨hL,hs,hc⟩,?_⟩
  rintro B ⟨hB,hsB,hcB⟩
  exact cuts_injective hB hL (hsB.trans hs.symm) (hcB.trans hc.symm)

/-- Zero-based mask: position `i` denotes the cut after the first `i+1` units. -/
def mask (L : List ℕ) : Finset ℕ := (cuts L).image (fun c => c-1)

@[simp] theorem mem_mask {i : ℕ} {L : List ℕ} : i ∈ mask L ↔ i+1 ∈ cuts L := by
  constructor
  · intro h
    obtain ⟨c,hc,he⟩ := Finset.mem_image.mp h
    have := (cuts_range hc).1
    rwa [show i+1=c by omega]
  · intro h
    exact Finset.mem_image.mpr ⟨i+1,h,by omega⟩

theorem mask_range {i : ℕ} {L : List ℕ} (h : i ∈ mask L) : i < L.sum-1 := by
  have := (cuts_range (mem_mask.mp h)).2
  omega

theorem card_mask (L : List ℕ) (hp : ∀ x ∈ L, 0<x) : (mask L).card=L.length-1 := by
  rw [mask, Finset.card_image_of_injOn, card_cuts L hp]
  intro a ha b hb hab
  have ha' := (cuts_range ha).1
  have hb' := (cuts_range hb).1
  change a-1=b-1 at hab
  omega

private theorem mask_eq_cuts_eq {A B : List ℕ} (h : mask A=mask B) : cuts A=cuts B := by
  ext c
  cases c with
  | zero => constructor <;> intro hc <;> have := (cuts_range hc).1 <;> omega
  | succ i => exact (mem_mask (L:=A) (i:=i)).symm.trans ((Finset.ext_iff.mp h i).trans mem_mask)

theorem exists_unique_parts_of_mask (n : ℕ) (S : Finset ℕ) (hs : ∀ i ∈ S, i<n-1) :
    ∃! L : List ℕ, (∀ x ∈ L, 0<x) ∧ L.sum=n ∧ mask L=S := by
  have hpos (c : ℕ) (hc : c ∈ S.image (fun i => i+1)) : 0<c ∧ c<n := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hc
    have := hs i hi
    omega
  obtain ⟨L,hL,hSum,hCuts⟩ := exists_parts_of_cuts n _ hpos
  have hMask : mask L=S := by
    ext i
    simp [mem_mask,hCuts]
  refine ⟨L,⟨hL,hSum,hMask⟩,?_⟩
  rintro B ⟨hB,hsB,hmB⟩
  exact cuts_injective hB hL (hsB.trans hSum.symm) (mask_eq_cuts_eq (hmB.trans hMask.symm))

/-- In the registered transport, a fine row is incident to the coarse column obtained by clearing one occupied bit. -/
theorem merge_iff_mask (A B : List ℕ) (hA : ∀ a ∈ A, 0<a) (hB : ∀ b ∈ B, 0<b)
    (ht : A.sum=B.sum) :
    (∃ (L R : List ℕ) (a b : ℕ), A=L++a::b::R ∧ B=L++(a+b)::R) ↔
      ∃ i ∈ mask A, mask B=(mask A).erase i := by
  rw [merge_iff_cut A B hA hB ht]
  constructor
  · rintro ⟨c,hc,he⟩
    cases c with
    | zero => have := (cuts_range hc).1; omega
    | succ i =>
      refine ⟨i,mem_mask.mpr hc,?_⟩
      ext j
      simp [mem_mask,he]
  · rintro ⟨i,hi,he⟩
    refine ⟨i+1,mem_mask.mp hi,?_⟩
    ext c
    cases c with
    | zero =>
      have ha : 0 ∉ cuts A := by intro h; have := (cuts_range h).1; omega
      have hb : 0 ∉ cuts B := by intro h; have := (cuts_range h).1; omega
      simp [ha,hb]
    | succ j =>
      simpa only [Finset.mem_erase, mem_mask, Nat.succ_ne_succ_iff] using Finset.ext_iff.mp he j

end CutIncidence
