import OMAReductions.R_oeis_a268084_R1_H2_R1

/-!
# OEIS A268084, the mixed case via partial prefix paths
Credit: @attaboy11. The pairing technique and basic count are from
billylubanski (#2416472, #2416630). For the parity-path motivation see
LRC07 (#2416492). The parent reduction is by jiyongparkphysics (#182684).

Group a prefix into disjoint pairs. Keep every even prefix and also the
midpoints of 00 and 11. Delete the midpoint of 01 or 10. The surviving
graph of the prefix ones count depends on just three pair symbols, since
the order of a mixed pair is immaterial. Count displacement vectors of
three-term progressions within this graph. Each is an actual square type.

H1 asserts a classification for paths whose repeated pairs use only one
letter. H2 asks only for a lower bound from monochromatic runs in the
two-letter case. Both are conjectural. The implication below includes
the argument excluding all members of the exceptional families.
-/

namespace OMA.R_oeis_a268084_R1_H2_R1_H2_R1
open OMA.S_oeis_a268084

def H1 : Prop :=
  ∀ (k : ℕ) (z : List Bool), z.length = 4*k+2 →
    (∃ b : Bool, ∀ j : ℕ, 2*j+2 ≤ z.length → (z.drop (2*j)).take 2 ≠ [b,b]) →
    (let f := fun i => (z.take i).count true
     let P := fun i : ℕ => i%2 = 0 ∨ f (i+1) - f (i-1) ≠ 1
     {s : ℕ × ℕ | ∃ i m : ℕ, 0 < m ∧ i+2*m ≤ z.length ∧ P i ∧ P (i+m) ∧ P (i+2*m) ∧
       f i + f (i+2*m) = 2*f (i+m) ∧ s = (m,f (i+m)-f i)}.ncard ≤ k) →
    ∃ (a : ℕ) (x : Bool) (B : List (List Bool)), 2*a+B.length = 2*k+1 ∧
      (∀ b ∈ B, b.Perm [false,true]) ∧
      z = List.replicate (2*a) x ++ B.flatten ++ List.replicate (2*a) x

def H2 : Prop :=
  ∀ (k : ℕ) (z : List Bool), z.length = 4*k+2 →
    (∀ b : Bool, ∃ j : ℕ, 2*j+2 ≤ z.length ∧ (z.drop (2*j)).take 2 = [b,b]) →
    (let f := fun i => (z.take i).count true
     let P := fun i : ℕ => i%2 = 0 ∨ f (i+1) - f (i-1) ≠ 1
     {s : ℕ × ℕ | ∃ i m : ℕ, 0 < m ∧ i+2*m ≤ z.length ∧ P i ∧ P (i+m) ∧ P (i+2*m) ∧
       f i + f (i+2*m) = 2*f (i+m) ∧ s = (m,f (i+m)-f i)}.ncard ≤ k) →
    ∃ a b : ℕ, k ≤ a+b ∧ List.replicate (2*a) false <:+: z ∧ List.replicate (2*b) true <:+: z

lemma block_perm (bs : List (List Bool))
    (h : ∀ b ∈ bs, b.Perm [false,true]) :
    bs.flatten.Perm (List.replicate bs.length [false,true]).flatten ∧
      bs.flatten.length = 2 * bs.length := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    have hb := h b (by simp)
    obtain ⟨hp,hl⟩ := ih (fun c hc => h c (by simp [hc]))
    rw [List.length_cons,List.replicate_succ,List.flatten_cons,List.flatten_cons]
    exact ⟨hb.append hp,by rw [List.length_append,hb.length_eq,hl];simp;omega⟩

lemma of_perm {X Y w : List Bool} (hf : X ++ Y <:+: w)
    (hp : X.Perm Y) (hpos : 0 < X.length) : X ++ Y ∈ abSq w := by
  refine ⟨hf,X.length,hpos,?_,?_⟩
  · rw [List.length_append,hp.length_eq]; omega
  · simpa using hp

theorem clean_lengths {w : List Bool} (bs : List (List Bool))
    (hb : ∀ b ∈ bs, b.Perm [false,true]) (hw : bs.flatten <:+: w)
    (j : ℕ) (hj : 0 < j) (hle : 2*j ≤ bs.length) :
    ∃ u ∈ abSq w, u.length = 4*j := by
  let X := bs.take j
  let Y := (bs.drop j).take j
  have hx : X.length = j := by simp [X, Nat.min_eq_left (by omega : j ≤ bs.length)]
  have hy : Y.length = j := by simp [Y, Nat.min_eq_left (by omega : j ≤ bs.length-j)]
  have Xp := block_perm X (fun b h => hb b (List.mem_of_mem_take h))
  have Yp := block_perm Y (fun b h => hb b (List.mem_of_mem_drop (List.mem_of_mem_take h)))
  rw [hx] at Xp
  rw [hy] at Yp
  have hi : X.flatten ++ Y.flatten <:+: bs.flatten := by
    refine ⟨[],((bs.drop j).drop j).flatten,?_⟩
    have ht : X ++ (Y ++ (bs.drop j).drop j) = bs := by simp [X,Y]
    simpa [List.flatten_append,List.append_assoc] using congrArg List.flatten ht
  refine ⟨_,of_perm (hi.trans hw) (Xp.1.trans Yp.1.symm) (by rw [Xp.2];omega),?_⟩
  rw [List.length_append,Xp.2,Yp.2];omega

lemma count_true_block (bs : List (List Bool)) (hb : ∀ b ∈ bs, b.Perm [false,true]) :
    bs.flatten.count true = bs.length := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    have h := (hb b (by simp)).count_eq true
    have t := ih (fun c hc => hb c (by simp [hc]))
    simp [List.count_append,h,t,Nat.add_comm]

lemma count_lengths {w : List Bool} {m : ℕ} (L : ℕ → ℕ)
    (occurs : ∀ j < m, ∃ u ∈ abSq w, u.length = L j)
    (inj : ∀ i < m, ∀ j < m, L i = L j → i = j) :
    m ≤ numNonequiv w := by
  classical
  let S := ((↑) : List Bool → Multiset Bool) '' abSq w
  have hf : (abSq w).Finite := by
    apply (w.sublists.toFinset.finite_toSet).subset
    intro u hu
    simpa only [Finset.mem_coe,List.mem_toFinset,List.mem_sublists] using hu.1.sublist
  have hinj : Set.InjOn L ((Finset.range m) : Set ℕ) :=
    fun i hi j hj => inj i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj)
  have hi : (↑((Finset.range m).image L) : Set ℕ) ⊆ Multiset.card '' S := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨u,hu,hlen⟩ := occurs j (Finset.mem_range.mp hj)
    exact ⟨↑u,⟨u,hu,rfl⟩,by simpa using hlen⟩
  have hs : S.Finite := hf.image _
  have h := (Set.ncard_le_ncard hi (hs.image _)).trans (Set.ncard_image_le hs)
  rw [Set.ncard_coe_finset,Finset.card_image_iff.mpr hinj,Finset.card_range] at h
  exact h



lemma count_abstract {α : Type} {w : List Bool} {m : ℕ}
    (key : Multiset Bool → α) (L : ℕ → α)
    (occurs : ∀ j < m, ∃ u ∈ abSq w, key ↑u = L j)
    (inj : ∀ i < m, ∀ j < m, L i = L j → i = j) :
    m ≤ numNonequiv w := by
  classical
  let S := ((↑) : List Bool → Multiset Bool) '' abSq w
  have hf : (abSq w).Finite := by
    apply (w.sublists.toFinset.finite_toSet).subset
    intro u hu
    simpa only [Finset.mem_coe,List.mem_toFinset,List.mem_sublists] using hu.1.sublist
  have hinj : Set.InjOn L ((Finset.range m) : Set ℕ) :=
    fun i hi j hj => inj i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj)
  have hi : (↑((Finset.range m).image L) : Set α) ⊆ key '' S := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨u,hu,hlen⟩ := occurs j (Finset.mem_range.mp hj)
    exact ⟨↑u,⟨u,hu,rfl⟩,hlen⟩
  have hs : S.Finite := hf.image _
  have h := (Set.ncard_le_ncard hi (hs.image _)).trans (Set.ncard_image_le hs)
  rw [Set.ncard_coe_finset,Finset.card_image_iff.mpr hinj,Finset.card_range] at h
  exact h

theorem clean_lengths_count {w : List Bool} (bs : List (List Bool))
    (hb : ∀ b ∈ bs, b.Perm [false,true]) (hw : bs.flatten <:+: w)
    (j : ℕ) (hj : 0 < j) (hle : 2*j ≤ bs.length) :
    ∃ u ∈ abSq w, u.length = 4*j ∧ u.count true = 2*j := by
  let X := bs.take j
  let Y := (bs.drop j).take j
  have hx : X.length = j := by simp [X, Nat.min_eq_left (by omega : j ≤ bs.length)]
  have hy : Y.length = j := by simp [Y, Nat.min_eq_left (by omega : j ≤ bs.length-j)]
  have hxok : ∀ b ∈ X, b.Perm [false,true] := fun b h => hb b (List.mem_of_mem_take h)
  have hyok : ∀ b ∈ Y, b.Perm [false,true] :=
    fun b h => hb b (List.mem_of_mem_drop (List.mem_of_mem_take h))
  have Xp := block_perm X hxok
  have Yp := block_perm Y hyok
  rw [hx] at Xp
  rw [hy] at Yp
  have hi : X.flatten ++ Y.flatten <:+: bs.flatten := by
    refine ⟨[],((bs.drop j).drop j).flatten,?_⟩
    have ht : X ++ (Y ++ (bs.drop j).drop j) = bs := by simp [X,Y]
    simpa [List.flatten_append,List.append_assoc] using congrArg List.flatten ht
  refine ⟨_,of_perm (hi.trans hw) (Xp.1.trans Yp.1.symm) (by rw [Xp.2];omega),?_,?_⟩
  · rw [List.length_append,Xp.2,Yp.2];omega
  · rw [List.count_append,count_true_block X hxok,count_true_block Y hyok,hx,hy]; omega

lemma pure_prefix {w : List Bool} {a : ℕ} {x : Bool}
    (ha : List.replicate (2*a) x <:+: w) (j : ℕ) (hj : 0 < j) (hja : j ≤ a) :
    List.replicate (2*j) x ∈ abSq w := by
  have hi : List.replicate (2*j) x <:+: List.replicate (2*a) x := by
    refine ⟨[],List.replicate (2*a-2*j) x,?_⟩
    rw [List.nil_append,← List.replicate_add,show 2*j+(2*a-2*j)=2*a by omega]
  have hf := hi.trans ha
  rw [show 2*j = j+j by omega, List.replicate_add] at hf ⊢
  exact of_perm hf (.refl _) (by simpa)

theorem pure_budget {w : List Bool} (a b : ℕ) (x : Bool)
    (ha : List.replicate (2*a) x <:+: w) (hb : List.replicate (2*b) (!x) <:+: w)
    (mix : ∃ u ∈ abSq w, false ∈ u ∧ true ∈ u) : a + b < numNonequiv w := by
  obtain ⟨u,hu,hf,ht⟩ := mix
  let K (s : Multiset Bool) :=
    if x ∈ s then if (!x) ∈ s then 0 else s.card else s.card+1
  let L (j : ℕ) := if j < a then 2*(j+1) else if j < a+b then 2*(j-a+1)+1 else 0
  apply count_abstract K L
  · intro j hj
    dsimp only [L]
    split_ifs with ja jab
    · refine ⟨_,pure_prefix ha (j+1) (by omega) (by omega),?_⟩
      cases x <;> simp [K,List.mem_replicate]
    · refine ⟨_,pure_prefix hb (j-a+1) (by omega) (by omega),?_⟩
      cases x <;> simp [K,List.mem_replicate]
    · exact ⟨u,hu,by cases x <;> simp [K,hf,ht]⟩
  · intro i hi j hj e
    dsimp only [L] at e
    split_ifs at e <;> omega

private lemma book_pair_choices (x : Bool) {p : List Bool} (h : p.Perm [false,true]) :
    p = [x,!x] ∨ p = [!x,x] := by
  have hl := h.length_eq
  have hc := h.count_eq true
  rcases p with _ | ⟨a,_|⟨b,_|⟨c,t⟩⟩⟩ <;> simp at hl
  cases x <;> cases a <;> cases b <;> simp_all

private lemma book_trailing_pair (x : Bool) (R : List (List Bool))
    (h : ∀ r ∈ R, r.Perm [false,true]) (hne : R ≠ []) :
    [!x,!x] <:+: ([x,!x] ++ R.flatten ++ [x,x]) ∨
    [x,!x,x,!x,x,x] <:+: ([x,!x] ++ R.flatten ++ [x,x]) := by
  induction R with
  | nil => contradiction
  | cons r rs ih =>
    rcases book_pair_choices x (h r (by simp)) with rfl|rfl
    · by_cases hem : rs = []
      · subst rs
        exact Or.inr ⟨[],[],by simp⟩
      have hsub : [x,!x] ++ rs.flatten ++ [x,x] <:+:
          [x,!x] ++ ([x,!x]::rs).flatten ++ [x,x] :=
        ⟨[x,!x],[],by simp⟩
      exact (ih (fun b hb => h b (by simp [hb])) hem).imp
        (fun e => e.trans hsub) (fun e => e.trans hsub)
    · exact Or.inl ⟨[x],[x] ++ rs.flatten ++ [x,x],by simp⟩

private lemma book_endpoint_factor {w : List Bool} (B : List (List Bool)) (x : Bool)
    (hb : ∀ b ∈ B, b.Perm [false,true])
    (hw : [x,x] ++ B.flatten ++ [x,x] <:+: w)
    (hlen : 3 ≤ B.length) :
    [!x,!x] <:+: w ∨ ∃ u ∈ abSq w, u.length = 6 ∧ u.count true ≠ u.length*x.toNat := by
  rcases B with _ | ⟨p,_|⟨q,R⟩⟩ <;> simp at hlen
  rcases book_pair_choices x (hb q (by simp)) with rfl|rfl
  · have hs : [x,!x] ++ R.flatten ++ [x,x] <:+: w :=
      List.IsInfix.trans (show _ <:+: [x,x] ++ (p::[x,!x]::R).flatten ++ [x,x] from
        ⟨[x,x]++p,[],by simp [List.append_assoc]⟩) hw
    rcases book_trailing_pair x R (fun b h => hb b (by simp [h])) (by
      intro h; subst R; simp at hlen) with hy|hsix
    · exact Or.inl (hy.trans hs)
    · exact Or.inr ⟨_,of_perm (X:=[x,!x,x]) (Y:=[!x,x,x])
        (hsix.trans hs) (by cases x <;> decide) (by simp),by simp,by cases x <;> decide⟩
  · rcases book_pair_choices x (hb p (by simp)) with rfl|rfl
    · exact Or.inl (List.IsInfix.trans ⟨[x,x,x],[x] ++ R.flatten ++ [x,x],by simp⟩ hw)
    · have hs : [x,x,!x,x,!x,x] <:+: w :=
        List.IsInfix.trans ⟨[],R.flatten ++ [x,x],by simp⟩ hw
      exact Or.inr ⟨_,of_perm (X:=[x,x,!x]) (Y:=[x,!x,x])
        hs (by cases x <;> decide) (by simp),by simp,by cases x <;> decide⟩

private lemma book_solid {w : List Bool} {a : ℕ} (x : Bool)
    (h : List.replicate (2*a) x <:+: w) (j : ℕ) (hj : 0 < j) (hle : j ≤ a) :
    ∃ u ∈ abSq w, u.length = 2*j ∧ u.count true = 2*j*x.toNat := by
  have hf : List.replicate j x ++ List.replicate j x <:+: List.replicate (2*a) x := by
    refine ⟨[],List.replicate (2*a-2*j) x,?_⟩
    simp only [List.nil_append,← List.replicate_add,show j+j+(2*a-2*j)=2*a by omega]
  refine ⟨_,of_perm (hf.trans h) (.refl _) (by simpa using hj),?_,?_⟩
  · simp [two_mul]
  · cases x <;> simp [List.count_replicate,two_mul]

/-- Count three disjoint families: solid powers, balanced squares, and
an additional non-solid factor of length two modulo four. -/
theorem strict_bookends {w : List Bool} (a : ℕ) (x : Bool) (B : List (List Bool))
    (ha : 0 < a) (hb : ∀ b ∈ B, b.Perm [false,true]) (hb3 : 3 ≤ B.length)
    (hw : List.replicate (2*a) x ++ B.flatten ++ List.replicate (2*a) x <:+: w) :
    a + B.length / 2 < numNonequiv w := by
  have hsolid : List.replicate (2*a) x <:+: w :=
    List.infix_append_left.trans (List.infix_append_left.trans hw)
  have hclean : B.flatten <:+: w :=
    List.infix_append_right.trans (List.infix_append_left.trans hw)
  have ends : [x,x] ++ B.flatten ++ [x,x] <:+: w := by
    apply List.IsInfix.trans _ hw
    refine ⟨List.replicate (2*a-2) x,List.replicate (2*a-2) x,?_⟩
    have hl : List.replicate (2*a-2) x ++ [x,x] = List.replicate (2*a) x := by
      change List.replicate (2*a-2) x ++ List.replicate 2 x = _
      rw [← List.replicate_add,show 2*a-2+2=2*a by omega]
    have hr : [x,x] ++ List.replicate (2*a-2) x = List.replicate (2*a) x := by
      change List.replicate 2 x ++ List.replicate (2*a-2) x = _
      rw [← List.replicate_add,show 2+(2*a-2)=2*a by omega]
    simp only [List.append_assoc,hr]
    rw [← List.append_assoc,hl]
  have extra : ∃ u ∈ abSq w, (u.length = 2 ∨ u.length = 6) ∧
      u.count true ≠ u.length*x.toNat := by
    rcases book_endpoint_factor B x hb ends hb3 with hyy|⟨u,hu,hl,hc⟩
    · exact ⟨_,of_perm (X:=[!x]) (Y:=[!x]) hyy (.refl _) (by simp),
        Or.inl rfl,by cases x <;> decide⟩
    · exact ⟨u,hu,Or.inr hl,hc⟩
  obtain ⟨u,hu,hl,hc⟩ := extra
  let L (j : ℕ) : ℕ × ℕ :=
    if j = 0 then (u.length,u.count true) else
    if j ≤ a then (2*j,2*j*x.toNat) else (4*(j-a),2*(j-a))
  apply count_abstract (m:=a+B.length/2+1) (fun v => (v.card,v.count true)) L
  · intro j hj
    dsimp only [L]
    split_ifs with hj0 hja
    · exact ⟨u,hu,by simp⟩
    · obtain ⟨v,hv,vl,vc⟩ := book_solid x hsolid j (by omega) hja
      exact ⟨v,hv,by simp [vl,vc]⟩
    · obtain ⟨v,hv,vl,vc⟩ := clean_lengths_count B hb hclean (j-a) (by omega) (by omega)
      exact ⟨v,hv,by simp [vl,vc]⟩
  · intro i hi j hj he
    dsimp only [L] at he
    cases x <;> simp only [Bool.toNat_true,Bool.toNat_false,Nat.mul_zero,Nat.mul_one] at he hc <;>
      split_ifs at he <;> simp only [Prod.mk.injEq] at he <;> omega

theorem alternating_of_no_double (k : ℕ) (w : List Bool) (hl : w.length = 2*k+1)
    (hd : ∀ x : Bool, ¬ [x,x] <:+: w) :
    ∃ a : Bool, w = (List.replicate k [a,!a]).flatten ++ [a] := by
  induction k generalizing w with
  | zero =>
    rcases w with _|⟨x,_|⟨y,t⟩⟩
    · simp at hl
    · exact ⟨x,rfl⟩
    · simp at hl
  | succ k ih =>
    rcases w with _|⟨x,_|⟨y,t⟩⟩
    · simp at hl
    · simp at hl
    simp only [List.length_cons] at hl
    obtain ⟨a,rfl⟩ := ih t (by omega) (fun z h => hd z (h.trans (show t <:+: x::y::t from ⟨[x,y],[],by simp⟩)))
    have xy : y ≠ x := by
      intro e; subst y
      exact hd x ⟨[],_,rfl⟩
    have ya : y ≠ a := by
      intro e; subst y
      cases k with
      | zero => exact hd a ⟨[x],[],rfl⟩
      | succ k => apply hd a; rw [List.replicate_succ,List.flatten_cons]; exact ⟨[x],_,rfl⟩
    have e : x = a ∧ y = !a := by cases x <;> cases y <;> cases a <;> simp_all
    exact ⟨a, by rw [e.1,e.2,List.replicate_succ]; rfl⟩

lemma bits_total (u : List Bool) : u.count false + u.count true = u.length := by
  induction u with
  | nil => simp
  | cons x u ih => cases x <;> simp <;> omega

lemma ordinate_add (w : List Bool) (i m : ℕ) :
    ((w.take (i+m)).count true) = ((w.take i).count true) + ((w.drop i).take m).count true := by
  rw [List.take_add,List.count_append]

theorem progression {w : List Bool} (i m : ℕ) (h : 0 < m) (hsize : i+2*m ≤ w.length)
    (he : ((w.take i).count true) + ((w.take (i+2*m)).count true) = 2*((w.take (i+m)).count true)) :
    ∃ u ∈ abSq w, u.length = 2*m ∧ u.count true = 2*(((w.take (i+m)).count true)-((w.take i).count true)) := by
  let X := (w.drop i).take m
  let Y := (w.drop (i+m)).take m
  have lx : X.length = m := by simp only [X,List.length_take,List.length_drop]; omega
  have ly : Y.length = m := by simp only [Y,List.length_take,List.length_drop]; omega
  have cx : ((w.take (i+m)).count true) = ((w.take i).count true) + X.count true := ordinate_add w i m
  have cy : ((w.take (i+2*m)).count true) = ((w.take (i+m)).count true) + Y.count true := by
    rw [show i+2*m = i+m+m by omega]
    exact ordinate_add w (i+m) m
  have hp : X.Perm Y := by
    apply List.perm_iff_count.mpr
    have tx := bits_total X
    have ty := bits_total Y
    intro z
    cases z <;> omega
  have hf : X ++ Y <:+: w := by
    refine ⟨w.take i,w.drop (i+m+m),?_⟩
    unfold X Y
    rw [← List.append_assoc,← List.take_add,← List.take_add]
    exact List.take_append_drop _ _
  refine ⟨_,of_perm hf hp (by omega),?_,?_⟩
  · rw [List.length_append]; omega
  · rw [List.count_append]; omega

lemma grid_count (z w : List Bool) (hz : z <:+: w) (k : ℕ) (hc : numNonequiv w = k) :
    (let f := fun i => (z.take i).count true
     let P := fun i : ℕ => i%2 = 0 ∨ f (i+1) - f (i-1) ≠ 1
     {s : ℕ × ℕ | ∃ i m : ℕ, 0 < m ∧ i+2*m ≤ z.length ∧ P i ∧ P (i+m) ∧ P (i+2*m) ∧
       f i + f (i+2*m) = 2*f (i+m) ∧ s = (m,f (i+m)-f i)}.ncard ≤ k) := by
  classical
  let S := ((↑) : List Bool → Multiset Bool) '' abSq w
  let key (u : Multiset Bool) := (u.card/2,u.count true/2)
  have hf : (abSq w).Finite := by
    apply (w.sublists.toFinset.finite_toSet).subset
    intro u hu
    simpa only [Finset.mem_coe,List.mem_toFinset,List.mem_sublists] using hu.1.sublist
  let f := fun i => (z.take i).count true
  let P := fun i : ℕ => i%2 = 0 ∨ f (i+1) - f (i-1) ≠ 1
  have hi : {s : ℕ × ℕ | ∃ i m : ℕ, 0 < m ∧ i+2*m ≤ z.length ∧ P i ∧ P (i+m) ∧
      P (i+2*m) ∧ f i + f (i+2*m) = 2*f (i+m) ∧ s = (m,f (i+m)-f i)} ⊆ key '' S := by
    rintro s ⟨i,m,hm,hs,_,_,_,he,rfl⟩
    obtain ⟨u,hu,hl,ht⟩ := progression (w:=z) i m hm hs he
    refine ⟨↑u,⟨u,⟨hu.1.trans hz,hu.2⟩,rfl⟩,?_⟩
    simp [key,hl,ht,f]
  have hs : S.Finite := hf.image _
  exact ((Set.ncard_le_ncard hi (hs.image _)).trans (Set.ncard_image_le hs)).trans hc.le

theorem main : H1 → H2 → OMA.R_oeis_a268084_R1_H2_R1.H2 := by
  intro one both k w len hc mix
  by_contra non
  have hd : ∃ x : Bool, [x,x] <:+: w := by
    by_contra! h
    exact non (alternating_of_no_double (2*k+1) w (by omega) h)
  let z := w.take (4*k+2)
  have hl : z.length = 4*k+2 := by simp [z,len]
  have hz : z <:+: w := ⟨[],w.drop (4*k+2),by simp [z]⟩
  have bound := grid_count z w hz k hc
  by_cases missing : ∃ b : Bool, ∀ j : ℕ, 2*j+2 ≤ z.length → (z.drop (2*j)).take 2 ≠ [b,b]
  · obtain ⟨a,x,B,sz,cp,ee⟩ := one k z hl missing bound
    rw [ee] at hz
    by_cases a0 : a = 0
    · subst a
      simp only [Nat.mul_zero,List.replicate_zero,List.nil_append,List.append_nil] at hz
      obtain ⟨b,hb⟩ := hd
      suffices k+1 ≤ numNonequiv w by omega
      apply count_lengths (fun j => if j = 0 then 2 else 4*j)
      · intro j hj
        by_cases j0 : j = 0
        · exact ⟨[b,b],of_perm (X := [b]) (Y := [b]) hb (.refl _) (by simp), by simp [j0]⟩
        simpa [j0] using clean_lengths B cp hz j (by omega) (by omega)
      intro i hi j hj e
      split_ifs at e <;> omega
    by_cases big : 3 ≤ B.length
    · have := strict_bookends a x B (by omega) cp big hz
      omega
    have solid : List.replicate (2*a) x <:+: w :=
      List.infix_append_left.trans (List.infix_append_left.trans hz)
    have := pure_budget a 0 x solid (by simp) mix
    omega
  push Not at missing
  obtain ⟨a,b,le,ha,hb⟩ := both k z hl missing bound
  have := pure_budget a b false (ha.trans hz) (hb.trans hz) mix
  omega

end OMA.R_oeis_a268084_R1_H2_R1_H2_R1
