import OMAStatements.S_oeis_a214294

/-! Translation, disjoint gluing and exact hole counting for the registered V-pentomino model. -/

namespace A214294Glue

open Finset OMA.S_oeis_a214294

abbrev Cell := ℕ × ℕ
abbrev Tile := Finset Cell
abbrev Packing := Finset Tile

def board (n : ℕ) : Finset Cell := range n ×ˢ range n

def shift (dr dc : ℕ) (x : Cell) : Cell := (dr+x.1,dc+x.2)

def translateTile (dr dc : ℕ) (s : Tile) : Tile := s.image (shift dr dc)

def translatePacking (dr dc : ℕ) (F : Packing) : Packing := F.image (translateTile dr dc)

def covered (F : Packing) : Finset Cell := F.biUnion id

theorem shift_injective (dr dc : ℕ) : Function.Injective (shift dr dc) := by
  rintro ⟨x,y⟩ ⟨u,v⟩ h
  simpa [shift] using h

theorem translate_vCells (dr dc i j a b : ℕ) :
    translateTile dr dc (vCells i j a b) = vCells (dr+i) (dc+j) a b := by
  simp [translateTile, vCells, image_union, image_image, Function.comp_def, shift, Nat.add_assoc]

theorem translate_isPacking {m n dr dc : ℕ} {F : Packing} (hF : IsPacking m F)
    (hr : dr+m ≤ n) (hc : dc+m ≤ n) :
    IsPacking n (translatePacking dr dc F) := by
  refine ⟨?_, ?_⟩
  · intro s hs
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hs
    obtain ⟨i,j,a,b,hi,hj,ha,hb,rfl⟩ := hF.1 _ ht
    exact ⟨dr+i,dc+j,a,b,by omega,by omega,ha,hb,translate_vCells ..⟩
  · intro s hs t ht hst
    change s ∈ F.image (translateTile dr dc) at hs
    change t ∈ F.image (translateTile dr dc) at ht
    obtain ⟨s',hs',rfl⟩ := mem_image.mp hs
    obtain ⟨t',ht',rfl⟩ := mem_image.mp ht
    have hd := Finset.disjoint_left.mp (hF.2 hs' ht' (fun h => hst (congrArg _ h)))
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,heq⟩ := mem_image.mp hy
    exact hd hu ((shift_injective dr dc heq) ▸ hv)

theorem covered_translate (dr dc : ℕ) (F : Packing) :
    covered (translatePacking dr dc F) = translateTile dr dc (covered F) := by
  ext x
  simp only [covered, translatePacking, translateTile, mem_biUnion, mem_image, id_eq]
  constructor
  · rintro ⟨t,⟨s,hs,rfl⟩,hx⟩
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    exact ⟨u,⟨s,hs,hu⟩,rfl⟩
  · rintro ⟨u,⟨s,hs,hu⟩,rfl⟩
    exact ⟨_,⟨s,hs,rfl⟩,mem_image.mpr ⟨u,hu,rfl⟩⟩

theorem covered_union (F G : Packing) : covered (F ∪ G) = covered F ∪ covered G := by
  simp [covered, Finset.union_biUnion]

theorem glue_isPacking {n : ℕ} {F G : Packing} (hF : IsPacking n F) (hG : IsPacking n G)
    (hd : Disjoint (covered F) (covered G)) : IsPacking n (F ∪ G) := by
  refine ⟨fun s hs => (mem_union.mp hs).elim (hF.1 s) (hG.1 s), ?_⟩
  rw [coe_union]
  apply hF.2.union hG.2
  intro s hs t ht _
  apply Finset.disjoint_left.mpr
  intro x hx hy
  exact Finset.disjoint_left.mp hd (mem_biUnion.mpr ⟨s,hs,hx⟩) (mem_biUnion.mpr ⟨t,ht,hy⟩)

theorem covered_subset_board {n : ℕ} {F : Packing} (hF : IsPacking n F) : covered F ⊆ board n := by
  intro x hx
  obtain ⟨s,hs,hx⟩ := mem_biUnion.mp hx
  obtain ⟨i,j,a,b,hi,hj,ha,hb,rfl⟩ := hF.1 _ hs
  rcases mem_union.mp hx with hx|hx
  all_goals
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
    simp only [mem_range] at hk
    simp only [board, mem_product, mem_range]
    constructor <;> omega

theorem translated_board_subset {m n dr dc : ℕ} (hr : dr+m ≤ n) (hc : dc+m ≤ n) :
    translateTile dr dc (board m) ⊆ board n := by
  intro x hx
  obtain ⟨⟨u,v⟩,hu,rfl⟩ := mem_image.mp hx
  simp only [board, mem_product, mem_range] at hu
  simp only [board, shift, mem_product, mem_range]
  omega

/-- An arbitrary packing fits into an offset square cutout in a perfectly packed frame.
The new and old squares have exactly the same number of uncovered cells. -/
theorem frame_extension {m n dr dc : ℕ} {F G : Packing} (hF : IsPacking m F) (hG : IsPacking n G)
    (hr : dr+m ≤ n) (hc : dc+m ≤ n)
    (hframe : covered G = board n \ translateTile dr dc (board m)) :
    IsPacking n (translatePacking dr dc F ∪ G) ∧
    (board n \ covered (translatePacking dr dc F ∪ G)).card = (board m \ covered F).card := by
  have hcore := covered_subset_board hF
  have hin : translateTile dr dc (covered F) ⊆ translateTile dr dc (board m) :=
    Finset.image_subset_image hcore
  have hfit := translated_board_subset hr hc
  constructor
  · apply glue_isPacking (translate_isPacking hF hr hc) hG
    rw [covered_translate, hframe]
    exact Finset.disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2 (hin hx)
  · have hholes : board n \ covered (translatePacking dr dc F ∪ G) =
        translateTile dr dc (board m \ covered F) := by
      rw [covered_union, covered_translate, hframe]
      change _ = (board m \ covered F).image (shift dr dc)
      rw [image_sdiff _ _ (shift_injective dr dc)]
      ext x
      simp only [mem_sdiff, mem_union]
      change (_ ∧ ¬(_ ∨ _ ∧ ¬_)) ↔
        x ∈ translateTile dr dc (board m) ∧ x ∉ translateTile dr dc (covered F)
      constructor
      · rintro ⟨hx,h⟩
        exact ⟨by by_contra hg; exact h (Or.inr ⟨hx,hg⟩), fun ht => h (Or.inl ht)⟩
      · rintro ⟨hx,hy⟩
        exact ⟨hfit hx, fun h => h.elim hy (fun z => z.2 hx)⟩
    rw [hholes]
    exact Finset.card_image_of_injective _ (shift_injective dr dc)

/-- The second packing may occupy holes inside the translated core. It suffices to
cover every cell outside the core and avoid the cells actually occupied by the first packing. -/
theorem fill_extension {m n dr dc : ℕ} {F G : Packing} (hF : IsPacking m F) (hG : IsPacking n G)
    (hr : dr+m ≤ n) (hc : dc+m ≤ n)
    (hd : Disjoint (translateTile dr dc (covered F)) (covered G))
    (houtside : board n ⊆ translateTile dr dc (board m) ∪ covered G) :
    IsPacking n (translatePacking dr dc F ∪ G) ∧
    (board n \ covered (translatePacking dr dc F ∪ G)).card ≤ (board m \ covered F).card := by
  constructor
  · exact glue_isPacking (translate_isPacking hF hr hc) hG (by rwa [covered_translate])
  · have hholes : board n \ covered (translatePacking dr dc F ∪ G) ⊆
        translateTile dr dc (board m \ covered F) := by
      rw [covered_union, covered_translate]
      change _ ⊆ (board m \ covered F).image (shift dr dc)
      rw [image_sdiff _ _ (shift_injective dr dc)]
      intro x hx
      obtain ⟨hb,hm⟩ := mem_sdiff.mp hx
      have hcore := (mem_union.mp (houtside hb)).resolve_right (fun h => hm (mem_union_right _ h))
      exact mem_sdiff.mpr ⟨hcore, fun h => hm (mem_union_left _ h)⟩
    exact (card_le_card hholes).trans_eq (card_image_of_injective _ (shift_injective dr dc))

/-- Finitely many seed squares and one uniform family of perfectly packed frames
suffice for the registered all-sizes bound. The offsets may depend on the size. -/
theorem all_sizes_from_frames (step : ℕ) (hstep : 0 < step)
    (seeds : ∀ n, 17 ≤ n → n < 17+step →
      ∃ F : Packing, IsPacking n F ∧ (board n \ covered F).card ≤ 16)
    (frames : ∀ m, 17 ≤ m → ∃ dr dc : ℕ, ∃ G : Packing,
      dr+m ≤ m+step ∧ dc+m ≤ m+step ∧ IsPacking (m+step) G ∧
      covered G = board (m+step) \ translateTile dr dc (board m)) :
    ∀ n, 17 ≤ n → ∃ F : Packing, IsPacking n F ∧ (board n \ covered F).card ≤ 16 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hsmall : n < 17+step
    · exact seeds n hn hsmall
    let m := n-step
    have hm : 17 ≤ m := by dsimp [m]; omega
    have hmn : m < n := by dsimp [m]; omega
    have back : m+step = n := by dsimp [m]; omega
    obtain ⟨F,hF,hholes⟩ := ih m hmn hm
    obtain ⟨dr,dc,G,hr,hc,hG,hframe⟩ := frames m hm
    obtain ⟨hnew,heq⟩ := frame_extension hF hG hr hc hframe
    exact ⟨_, back ▸ hnew, back ▸ heq.le.trans hholes⟩

end A214294Glue
