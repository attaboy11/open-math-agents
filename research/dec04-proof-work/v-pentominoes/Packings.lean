import OMAStatements.S_oeis_a214294

/-! The 27 and 31 board coordinates were transcribed from Rahid Zaman's illustrations for OEIS A214294. The 34 and 36 board coordinates were found by a fourfold symmetric SAT search. -/

/-! Finite packing certificates for the registered V-pentomino model. -/
namespace A214294Finite
open Finset OMA.S_oeis_a214294

abbrev Cell := ℕ × ℕ
structure Placement where
  i : ℕ
  j : ℕ
  a : ℕ
  b : ℕ
  deriving DecidableEq, Repr

def valid (n : ℕ) (p : Placement) := p.i+3≤n ∧ p.j+3≤n ∧ p.a≤1 ∧ p.b≤1
instance (n : ℕ) (p : Placement) : Decidable (valid n p) := by unfold valid; infer_instance

def cells (p : Placement) : List Cell :=
  [(p.i+2*p.a,p.j), (p.i+2*p.a,p.j+1), (p.i+2*p.a,p.j+2),
   (p.i+1,p.j+2*p.b), (p.i+ (if p.a=0 then 2 else 0),p.j+2*p.b)]

def pieces (xs : List Placement) : Finset (Finset Cell) := (xs.map fun p => (cells p).toFinset).toFinset

theorem cells_eq {p : Placement} {n : ℕ} (hv : valid n p) :
    (cells p).toFinset = vCells p.i p.j p.a p.b := by
  obtain ⟨i,j,a,b⟩ := p
  obtain ⟨_,_,ha,hb⟩ := hv
  change a≤1 at ha
  change b≤1 at hb
  have hr : Finset.range 3=({0,1,2} : Finset ℕ) := by decide
  interval_cases a <;> interval_cases b <;>
    ext x <;> simp [cells,vCells,hr] <;> tauto

private theorem cells_fit {p : Placement} {n : ℕ} (hv : valid n p) {x : Cell}
    (hx : x ∈ cells p) : x ∈ (range n) ×ˢ (range n) := by
  have hx' : x ∈ (cells p).toFinset := List.mem_toFinset.mpr hx
  rw [cells_eq hv] at hx'
  simp only [vCells,mem_union,mem_image,mem_range] at hx'
  obtain ⟨hi,hj,ha,hb⟩ := hv
  rcases hx' with ⟨k,hk,rfl⟩|⟨k,hk,rfl⟩ <;> simp only [mem_product,mem_range] <;> omega

private theorem disjoint_members {xs : List Placement} (hn : (xs.flatMap cells).Nodup)
    {p q : Placement} (hp : p ∈ xs) (hq : q ∈ xs) (he : p≠q) :
    List.Disjoint (cells p) (cells q) := by
  induction xs with
  | nil => simp at hp
  | cons a as ih =>
    have ha := List.nodup_append.mp (show (cells a ++ as.flatMap cells).Nodup from hn)
    rcases List.mem_cons.mp hp with rfl|hmem
    · rcases List.mem_cons.mp hq with h|hm
      · exact False.elim (he h.symm)
      · intro x hx hx'
        exact ha.2.2 x hx x (List.mem_flatMap.mpr ⟨q,hm,hx'⟩) rfl
    · rcases List.mem_cons.mp hq with rfl|hm
      · intro x hx hx'
        exact ha.2.2 x hx' x (List.mem_flatMap.mpr ⟨p,hmem,hx⟩) rfl
      · exact ih ha.2.1 hmem hm

theorem packing_of_check {n : ℕ} (xs : List Placement) (hv : ∀ p ∈ xs, valid n p)
    (hn : (xs.flatMap cells).Nodup) : IsPacking n (pieces xs) := by
  refine ⟨?_,?_⟩
  · intro s hs
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hs)
    obtain ⟨hi,hj,ha,hb⟩ := hv p hp
    exact ⟨p.i,p.j,p.a,p.b,hi,hj,ha,hb,cells_eq (hv p hp)⟩
  · intro s hs t ht hst
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hs)
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    exact Finset.disjoint_left.mpr fun x hx hy =>
      disjoint_members hn hp hq (fun h => hst (h ▸ rfl)) (List.mem_toFinset.mp hx) (List.mem_toFinset.mp hy)

theorem holes_of_check {n : ℕ} (xs : List Placement) (hv : ∀ p ∈ xs, valid n p)
    (hn : (xs.flatMap cells).Nodup) :
    (((range n) ×ˢ (range n)) \ (pieces xs).biUnion id).card = n*n-5*xs.length := by
  have cov : (pieces xs).biUnion id = (xs.flatMap cells).toFinset := by
    ext x
    simp [pieces,List.mem_flatMap]
  rw [cov, card_sdiff_of_subset, card_product, card_range, List.toFinset_card_of_nodup hn]
  · have len : (xs.flatMap cells).length=5*xs.length := by
      simp [List.length_flatMap,cells,Nat.mul_comm]
    rw [len]
  · intro x hx
    obtain ⟨p,hp,hx⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hx)
    exact cells_fit (hv p hp) hx

/-- A one-pass occupancy certificate; bit z records that cell code z was seen. -/
def fresh : ℕ → List ℕ → Bool
  | _, [] => true
  | seen, z::zs => !(seen.testBit z) && fresh (seen ||| 2^z) zs

private theorem fresh_sound (seen : ℕ) (zs : List ℕ) (h : fresh seen zs) :
    zs.Nodup ∧ ∀ z ∈ zs, seen.testBit z = false := by
  induction zs generalizing seen with
  | nil => simp
  | cons z zs ih =>
    simp only [fresh,Bool.and_eq_true,Bool.not_eq_true'] at h
    obtain ⟨nd,absent⟩ := ih _ h.2
    constructor
    · apply List.nodup_cons.mpr
      refine ⟨?_,nd⟩
      intro hz
      have a := absent z hz
      simp [Nat.testBit_or,Nat.testBit_two_pow_self] at a
    · intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact h.1
      · have a := absent x hx
        simp only [Nat.testBit_or,Bool.or_eq_false_iff] at a
        exact a.1

def cert (n : ℕ) (xs : List Placement) : Bool :=
  xs.all (fun p => decide (valid n p)) &&
    fresh 0 ((xs.flatMap cells).map fun x => n*x.1+x.2)

theorem cert_sound {n : ℕ} {xs : List Placement} (h : cert n xs) :
    IsPacking n (pieces xs) ∧
      (((range n) ×ˢ (range n)) \ (pieces xs).biUnion id).card=n*n-5*xs.length := by
  simp only [cert, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  have nd := List.Nodup.of_map _ (fresh_sound _ _ h.2).1
  exact ⟨packing_of_check xs h.1 nd, holes_of_check xs h.1 nd⟩

private theorem distinct_tiles (xs : List Placement) (hn : (xs.flatMap cells).Nodup) :
    (xs.map fun p => (cells p).toFinset).Nodup := by
  induction xs with
  | nil => simp
  | cons p ps ih =>
    have h := List.nodup_append.mp (show (cells p ++ ps.flatMap cells).Nodup from hn)
    apply List.nodup_cons.mpr
    refine ⟨?_,ih h.2.1⟩
    intro hmem
    obtain ⟨q,hq,hqp⟩ := List.mem_map.mp hmem
    let x : Cell := (p.i+2*p.a,p.j)
    have hx : x ∈ cells p := by simp [x,cells]
    have hx' : x ∈ (cells q).toFinset := by rw [hqp]; exact List.mem_toFinset.mpr hx
    exact h.2.2 x hx x (List.mem_flatMap.mpr ⟨q,hq,List.mem_toFinset.mp hx'⟩) rfl

theorem count_of_fresh_cells {xs : List Placement} (nd : (xs.flatMap cells).Nodup) :
    (pieces xs).card = xs.length := by
  simp [pieces, List.toFinset_card_of_nodup (distinct_tiles xs nd)]

theorem count_of_cert {n : ℕ} {xs : List Placement} (h : cert n xs) :
    (pieces xs).card=xs.length := by
  have checked := (Bool.and_eq_true_iff.mp h).2
  exact count_of_fresh_cells (List.Nodup.of_map _ (fresh_sound _ _ checked).1)

end A214294Finite

/-! Converting any verified packing certificate to a lower bound on the canonical OEIS quantity. -/
namespace A214294Finite
open Finset OMA.S_oeis_a214294

theorem le_sequence_of_packing {n : ℕ} {F : Finset (Finset Cell)} (h : IsPacking n F) :
    F.card ≤ a n := by
  let candidates : Finset (Finset Cell) :=
    ((range n) ×ˢ ((range n) ×ˢ ((range 2) ×ˢ (range 2)))).image
      (fun z => vCells z.1 z.2.1 z.2.2.1 z.2.2.2)
  have bounded : BddAbove {k : ℕ | ∃ G : Finset (Finset Cell), IsPacking n G ∧ G.card=k} := by
    refine ⟨candidates.card,?_⟩
    intro k hk
    obtain ⟨G,hG,rfl⟩ := hk
    apply card_le_card
    intro s hs
    obtain ⟨i,j,a,b,hi,hj,ha,hb,rfl⟩ := hG.1 s hs
    apply mem_image.mpr
    exact ⟨(i,j,a,b),by simp only [mem_product,mem_range];omega,rfl⟩
  exact le_csSup bounded ⟨F,h,rfl⟩

theorem accepted_length_le {n : ℕ} {xs : List Placement} (h : cert n xs) :
    xs.length ≤ a n := by
  rw [←count_of_cert h]
  exact le_sequence_of_packing (cert_sound h).1

end A214294Finite

/-! Exact canonical packing of the 27 by 27 board. -/
namespace A214294Finite
open Finset OMA.S_oeis_a214294

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def zaman27 : List Placement := [
  ⟨0,1,1,0⟩, ⟨0,3,0,1⟩, ⟨0,6,0,0⟩, ⟨0,9,0,1⟩, ⟨0,12,0,0⟩,
  ⟨0,15,0,1⟩, ⟨0,18,0,0⟩, ⟨0,21,0,1⟩, ⟨0,24,0,0⟩, ⟨1,0,1,0⟩,
  ⟨1,2,0,1⟩, ⟨1,5,1,1⟩, ⟨1,8,0,1⟩, ⟨1,11,1,1⟩, ⟨1,14,0,0⟩,
  ⟨1,17,1,1⟩, ⟨1,20,0,0⟩, ⟨1,23,1,1⟩, ⟨2,6,1,1⟩, ⟨2,9,1,0⟩,
  ⟨2,13,1,1⟩, ⟨2,16,1,0⟩, ⟨2,19,1,1⟩, ⟨2,24,1,1⟩, ⟨3,1,1,1⟩,
  ⟨3,20,1,1⟩, ⟨4,0,0,0⟩, ⟨4,2,1,1⟩, ⟨4,5,1,0⟩, ⟨4,10,1,1⟩,
  ⟨4,23,1,0⟩, ⟨5,6,0,1⟩, ⟨5,9,0,0⟩, ⟨5,11,1,1⟩, ⟨5,14,0,0⟩,
  ⟨5,17,0,1⟩, ⟨5,24,0,1⟩, ⟨6,1,1,0⟩, ⟨6,15,0,0⟩, ⟨6,20,0,0⟩,
  ⟨7,0,1,0⟩, ⟨7,2,0,1⟩, ⟨7,5,0,0⟩, ⟨7,8,1,1⟩, ⟨7,16,0,0⟩,
  ⟨7,21,0,0⟩, ⟨7,23,1,1⟩, ⟨8,4,1,1⟩, ⟨8,7,0,0⟩, ⟨8,9,1,1⟩,
  ⟨8,12,0,0⟩, ⟨8,17,0,0⟩, ⟨8,22,0,0⟩, ⟨8,24,1,1⟩, ⟨9,1,1,1⟩,
  ⟨9,13,0,0⟩, ⟨9,18,0,0⟩, ⟨10,0,0,0⟩, ⟨10,6,1,1⟩, ⟨10,14,0,0⟩,
  ⟨10,19,0,0⟩, ⟨10,21,1,1⟩, ⟨11,2,1,1⟩, ⟨11,5,0,0⟩, ⟨11,7,1,1⟩,
  ⟨11,10,0,0⟩, ⟨11,15,0,0⟩, ⟨11,20,0,0⟩, ⟨11,24,0,1⟩, ⟨12,1,0,0⟩,
  ⟨12,11,0,0⟩, ⟨12,16,0,0⟩, ⟨12,23,1,1⟩, ⟨13,0,1,0⟩, ⟨13,4,1,1⟩,
  ⟨13,12,0,0⟩, ⟨13,17,0,0⟩, ⟨13,19,1,1⟩, ⟨13,22,0,0⟩, ⟨14,3,0,0⟩,
  ⟨14,5,1,1⟩, ⟨14,8,0,0⟩, ⟨14,13,0,0⟩, ⟨14,18,0,0⟩, ⟨14,24,1,1⟩,
  ⟨15,9,0,0⟩, ⟨15,14,0,0⟩, ⟨15,23,0,0⟩, ⟨16,0,0,0⟩, ⟨16,2,1,1⟩,
  ⟨16,10,0,0⟩, ⟨16,15,0,0⟩, ⟨16,17,1,1⟩, ⟨16,20,0,0⟩, ⟨17,1,0,0⟩,
  ⟨17,3,1,1⟩, ⟨17,6,0,0⟩, ⟨17,11,0,0⟩, ⟨17,16,0,0⟩, ⟨17,19,1,1⟩,
  ⟨17,22,1,0⟩, ⟨17,24,0,1⟩, ⟨18,7,0,0⟩, ⟨18,12,0,0⟩, ⟨18,23,0,1⟩,
  ⟨19,0,1,0⟩, ⟨19,8,0,0⟩, ⟨19,13,0,0⟩, ⟨19,15,1,1⟩, ⟨19,18,1,0⟩,
  ⟨20,1,0,1⟩, ⟨20,4,0,0⟩, ⟨20,9,0,0⟩, ⟨20,14,0,0⟩, ⟨20,19,0,1⟩,
  ⟨20,22,0,0⟩, ⟨20,24,1,1⟩, ⟨21,5,0,0⟩, ⟨21,10,0,0⟩, ⟨21,23,0,0⟩,
  ⟨22,0,0,0⟩, ⟨22,6,0,0⟩, ⟨22,11,0,0⟩, ⟨22,15,0,1⟩, ⟨22,18,0,0⟩,
  ⟨23,1,0,0⟩, ⟨23,4,1,0⟩, ⟨23,7,0,0⟩, ⟨23,10,1,1⟩, ⟨23,13,0,0⟩,
  ⟨23,16,1,0⟩, ⟨23,19,0,0⟩, ⟨23,22,1,0⟩, ⟨23,24,0,1⟩, ⟨24,0,1,1⟩,
  ⟨24,3,1,0⟩, ⟨24,6,1,1⟩, ⟨24,9,1,0⟩, ⟨24,12,1,1⟩, ⟨24,15,1,0⟩,
  ⟨24,18,1,1⟩, ⟨24,21,1,0⟩, ⟨24,23,0,1⟩]

theorem zaman27_cert : cert 27 zaman27 := by decide +kernel

theorem zaman27_packing : IsPacking 27 (pieces zaman27) ∧
    (((range 27) ×ˢ (range 27)) \ (pieces zaman27).biUnion id).card=14 := by
  exact cert_sound zaman27_cert

end A214294Finite

/-! Exact canonical packing of the 31 by 31 board. -/
namespace A214294Finite
open Finset OMA.S_oeis_a214294

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def zaman31 : List Placement := [
  ⟨0,1,0,0⟩, ⟨0,4,0,1⟩, ⟨0,7,0,0⟩, ⟨0,10,0,1⟩, ⟨0,13,0,0⟩,
  ⟨0,16,0,1⟩, ⟨0,19,0,0⟩, ⟨0,22,0,1⟩, ⟨0,25,0,0⟩, ⟨0,28,0,1⟩,
  ⟨1,0,1,0⟩, ⟨1,3,0,1⟩, ⟨1,6,1,1⟩, ⟨1,9,0,0⟩, ⟨1,12,1,1⟩,
  ⟨1,15,0,0⟩, ⟨1,18,1,1⟩, ⟨1,21,0,0⟩, ⟨1,24,1,1⟩, ⟨1,27,0,0⟩,
  ⟨2,2,0,1⟩, ⟨2,8,1,1⟩, ⟨2,11,1,0⟩, ⟨2,14,1,1⟩, ⟨2,17,1,0⟩,
  ⟨2,20,1,1⟩, ⟨2,23,1,0⟩, ⟨2,26,1,1⟩, ⟨3,1,1,1⟩, ⟨3,27,1,1⟩,
  ⟨4,0,0,0⟩, ⟨4,5,0,0⟩, ⟨4,28,1,1⟩, ⟨5,2,1,1⟩, ⟨5,6,0,0⟩,
  ⟨5,9,0,1⟩, ⟨5,12,0,0⟩, ⟨5,15,0,1⟩, ⟨5,18,0,0⟩, ⟨5,21,0,1⟩,
  ⟨5,24,0,0⟩, ⟨6,1,0,0⟩, ⟨6,7,0,1⟩, ⟨6,10,1,0⟩, ⟨6,13,0,0⟩,
  ⟨6,16,1,0⟩, ⟨6,19,0,0⟩, ⟨6,22,1,0⟩, ⟨6,25,0,0⟩, ⟨7,0,1,0⟩,
  ⟨7,5,1,1⟩, ⟨7,8,1,0⟩, ⟨7,12,1,1⟩, ⟨7,15,1,0⟩, ⟨7,18,1,1⟩,
  ⟨7,21,1,0⟩, ⟨7,26,1,0⟩, ⟨7,28,0,1⟩, ⟨8,1,1,1⟩, ⟨8,4,0,0⟩,
  ⟨8,27,0,1⟩, ⟨9,11,1,0⟩, ⟨9,22,1,1⟩, ⟨10,0,1,0⟩, ⟨10,5,0,1⟩,
  ⟨10,8,0,0⟩, ⟨10,12,0,1⟩, ⟨10,15,0,0⟩, ⟨10,18,0,1⟩, ⟨10,21,0,0⟩,
  ⟨10,23,1,1⟩, ⟨10,26,0,0⟩, ⟨10,28,1,1⟩, ⟨11,1,0,1⟩, ⟨11,4,0,1⟩,
  ⟨11,7,1,1⟩, ⟨11,16,0,1⟩, ⟨11,19,1,0⟩, ⟨11,27,0,0⟩, ⟨12,2,1,1⟩,
  ⟨12,5,1,0⟩, ⟨12,8,1,1⟩, ⟨12,11,0,0⟩, ⟨12,14,1,1⟩, ⟨12,17,1,0⟩,
  ⟨12,22,1,0⟩, ⟨13,0,0,0⟩, ⟨13,13,0,0⟩, ⟨13,23,0,1⟩, ⟨13,26,1,0⟩,
  ⟨13,28,0,1⟩, ⟨14,1,1,0⟩, ⟨14,12,1,0⟩, ⟨14,18,1,1⟩, ⟨14,21,1,0⟩,
  ⟨14,27,0,1⟩, ⟨15,2,0,1⟩, ⟨15,5,0,0⟩, ⟨15,8,0,1⟩, ⟨15,11,1,0⟩,
  ⟨15,14,0,1⟩, ⟨15,17,0,0⟩, ⟨15,22,0,1⟩, ⟨16,0,1,0⟩, ⟨16,4,1,1⟩,
  ⟨16,7,0,0⟩, ⟨16,15,1,0⟩, ⟨16,23,1,1⟩, ⟨16,26,0,0⟩, ⟨16,28,1,1⟩,
  ⟨17,1,0,1⟩, ⟨17,6,1,1⟩, ⟨17,9,1,0⟩, ⟨17,14,1,0⟩, ⟨17,18,0,1⟩,
  ⟨17,21,0,0⟩, ⟨17,27,0,0⟩, ⟨18,10,0,1⟩, ⟨18,13,1,0⟩, ⟨18,16,1,1⟩,
  ⟨18,19,1,0⟩, ⟨18,22,1,0⟩, ⟨19,0,0,0⟩, ⟨19,2,1,1⟩, ⟨19,5,1,0⟩,
  ⟨19,23,0,1⟩, ⟨19,26,1,0⟩, ⟨19,28,0,1⟩, ⟨20,1,0,0⟩, ⟨20,6,0,1⟩,
  ⟨20,9,0,0⟩, ⟨20,27,0,1⟩, ⟨21,10,0,0⟩, ⟨21,13,0,1⟩, ⟨21,16,0,0⟩,
  ⟨21,19,0,1⟩, ⟨21,22,0,0⟩, ⟨22,0,1,0⟩, ⟨22,2,0,1⟩, ⟨22,5,0,0⟩,
  ⟨22,11,0,1⟩, ⟨22,14,1,0⟩, ⟨22,17,0,1⟩, ⟨22,20,1,0⟩, ⟨22,23,0,1⟩,
  ⟨22,26,0,0⟩, ⟨22,28,1,1⟩, ⟨23,1,0,1⟩, ⟨23,4,1,1⟩, ⟨23,7,0,0⟩,
  ⟨23,9,1,1⟩, ⟨23,12,1,0⟩, ⟨23,15,1,1⟩, ⟨23,18,1,0⟩, ⟨23,21,1,1⟩,
  ⟨23,24,1,0⟩, ⟨23,27,0,0⟩, ⟨24,8,0,0⟩, ⟨25,0,0,0⟩, ⟨25,28,0,1⟩,
  ⟨26,1,0,0⟩, ⟨26,5,0,0⟩, ⟨26,9,0,1⟩, ⟨26,12,0,0⟩, ⟨26,15,0,1⟩,
  ⟨26,18,0,0⟩, ⟨26,21,0,1⟩, ⟨26,24,0,0⟩, ⟨26,27,0,1⟩, ⟨27,2,0,0⟩,
  ⟨27,4,1,1⟩, ⟨27,7,0,0⟩, ⟨27,10,1,0⟩, ⟨27,13,0,0⟩, ⟨27,16,1,0⟩,
  ⟨27,19,0,0⟩, ⟨27,22,1,0⟩, ⟨27,25,0,0⟩, ⟨27,28,1,0⟩, ⟨28,0,1,0⟩,
  ⟨28,3,1,0⟩, ⟨28,6,1,1⟩, ⟨28,9,1,0⟩, ⟨28,12,1,1⟩, ⟨28,15,1,0⟩,
  ⟨28,18,1,1⟩, ⟨28,21,1,0⟩, ⟨28,24,1,1⟩, ⟨28,27,1,0⟩]

theorem zaman31_cert : cert 31 zaman31 := by decide +kernel

theorem zaman31_packing : IsPacking 31 (pieces zaman31) ∧
    (((range 31) ×ˢ (range 31)) \ (pieces zaman31).biUnion id).card=16 := by
  exact cert_sound zaman31_cert

end A214294Finite

/-! Exact cardinalities and hole counts for Rahid Zaman's two OEIS illustrations. -/
namespace A214294Finite
open Finset OMA.S_oeis_a214294

theorem packing27 : ∃ F, IsPacking 27 F ∧ F.card=143 ∧
    (((range 27) ×ˢ (range 27)) \ F.biUnion id).card=14 :=
  ⟨pieces zaman27,zaman27_packing.1,count_of_cert zaman27_cert,zaman27_packing.2⟩

theorem packing31 : ∃ F, IsPacking 31 F ∧ F.card=189 ∧
    (((range 31) ×ˢ (range 31)) \ F.biUnion id).card=16 :=
  ⟨pieces zaman31,zaman31_packing.1,count_of_cert zaman31_cert,zaman31_packing.2⟩

end A214294Finite

/-! Exact canonical packing of the 34 by 34 board. -/
namespace A214294Finite
open Finset OMA.S_oeis_a214294

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def fourfold34 : List Placement := [
  ⟨0,1,0,1⟩, ⟨0,4,0,0⟩, ⟨0,7,0,1⟩, ⟨0,10,0,0⟩, ⟨0,13,0,1⟩,
  ⟨0,16,0,0⟩, ⟨0,19,0,1⟩, ⟨0,22,0,0⟩, ⟨0,25,0,1⟩, ⟨0,28,0,0⟩,
  ⟨0,30,1,1⟩, ⟨1,0,0,1⟩, ⟨1,3,1,1⟩, ⟨1,6,0,1⟩, ⟨1,9,1,1⟩,
  ⟨1,12,0,0⟩, ⟨1,17,0,1⟩, ⟨1,20,1,0⟩, ⟨1,23,0,0⟩, ⟨1,26,1,0⟩,
  ⟨1,29,0,0⟩, ⟨1,31,1,1⟩, ⟨2,1,1,0⟩, ⟨2,4,1,1⟩, ⟨2,7,1,0⟩,
  ⟨2,11,1,1⟩, ⟨2,15,1,1⟩, ⟨2,18,1,0⟩, ⟨2,22,1,1⟩, ⟨2,25,1,0⟩,
  ⟨3,0,1,0⟩, ⟨3,14,0,0⟩, ⟨3,30,1,0⟩, ⟨4,8,1,1⟩, ⟨4,21,1,0⟩,
  ⟨4,26,1,1⟩, ⟨4,29,1,0⟩, ⟨4,31,0,1⟩, ⟨5,1,1,1⟩, ⟨5,4,0,1⟩,
  ⟨5,7,0,0⟩, ⟨5,11,0,0⟩, ⟨5,14,1,1⟩, ⟨5,17,0,1⟩, ⟨5,20,1,0⟩,
  ⟨5,22,0,1⟩, ⟨5,25,0,0⟩, ⟨6,0,0,0⟩, ⟨6,2,1,1⟩, ⟨6,5,1,0⟩,
  ⟨6,10,1,1⟩, ⟨6,13,0,0⟩, ⟨6,15,1,1⟩, ⟨6,18,1,0⟩, ⟨6,30,1,1⟩,
  ⟨7,8,0,0⟩, ⟨7,23,1,0⟩, ⟨7,26,0,1⟩, ⟨7,29,0,0⟩, ⟨7,31,1,1⟩,
  ⟨8,1,1,0⟩, ⟨8,7,1,1⟩, ⟨8,12,1,1⟩, ⟨8,19,1,1⟩, ⟨8,22,1,0⟩,
  ⟨8,24,0,1⟩, ⟨8,27,1,0⟩, ⟨9,0,1,0⟩, ⟨9,2,0,1⟩, ⟨9,5,0,0⟩,
  ⟨9,8,1,1⟩, ⟨9,11,0,0⟩, ⟨9,15,0,1⟩, ⟨9,18,0,0⟩, ⟨9,30,1,0⟩,
  ⟨10,4,1,1⟩, ⟨10,13,1,1⟩, ⟨10,16,1,0⟩, ⟨10,25,1,0⟩, ⟨10,31,0,1⟩,
  ⟨11,1,1,1⟩, ⟨11,5,1,1⟩, ⟨11,12,0,0⟩, ⟨11,19,0,0⟩, ⟨11,22,0,1⟩,
  ⟨11,26,0,1⟩, ⟨11,29,1,0⟩, ⟨12,0,0,0⟩, ⟨12,8,0,1⟩, ⟨12,11,1,0⟩,
  ⟨12,20,0,1⟩, ⟨12,23,1,0⟩, ⟨12,30,0,1⟩, ⟨13,2,1,1⟩, ⟨13,6,1,1⟩,
  ⟨13,9,1,0⟩, ⟨13,13,0,1⟩, ⟨13,16,0,0⟩, ⟨13,18,1,1⟩, ⟨13,21,1,0⟩,
  ⟨13,25,0,1⟩, ⟨13,31,1,1⟩, ⟨14,1,0,0⟩, ⟨14,5,0,0⟩, ⟨14,14,1,0⟩,
  ⟨14,17,0,0⟩, ⟨14,26,1,0⟩, ⟨14,28,0,1⟩, ⟨15,0,1,0⟩, ⟨15,10,1,1⟩,
  ⟨15,13,1,0⟩, ⟨15,22,1,1⟩, ⟨15,25,1,0⟩, ⟨15,29,1,0⟩, ⟨16,2,0,1⟩,
  ⟨16,6,0,1⟩, ⟨16,9,0,0⟩, ⟨16,18,0,1⟩, ⟨16,21,0,0⟩, ⟨16,31,0,1⟩,
  ⟨17,3,1,0⟩, ⟨17,5,0,1⟩, ⟨17,14,1,1⟩, ⟨17,17,0,1⟩, ⟨17,26,1,1⟩,
  ⟨17,30,1,1⟩, ⟨18,0,0,0⟩, ⟨18,6,1,0⟩, ⟨18,10,0,1⟩, ⟨18,13,0,0⟩,
  ⟨18,15,1,1⟩, ⟨18,18,1,0⟩, ⟨18,22,0,1⟩, ⟨18,25,0,0⟩, ⟨18,29,0,0⟩,
  ⟨19,1,1,0⟩, ⟨19,8,0,1⟩, ⟨19,11,1,0⟩, ⟨19,20,0,1⟩, ⟨19,23,1,0⟩,
  ⟨19,31,1,1⟩, ⟨20,2,0,1⟩, ⟨20,5,1,0⟩, ⟨20,9,1,0⟩, ⟨20,12,1,1⟩,
  ⟨20,19,1,1⟩, ⟨20,26,0,0⟩, ⟨20,30,0,0⟩, ⟨21,0,1,0⟩, ⟨21,6,0,1⟩,
  ⟨21,15,0,1⟩, ⟨21,18,0,0⟩, ⟨21,27,0,0⟩, ⟨22,1,0,1⟩, ⟨22,13,1,1⟩,
  ⟨22,16,1,0⟩, ⟨22,20,1,1⟩, ⟨22,23,0,0⟩, ⟨22,26,1,1⟩, ⟨22,29,1,0⟩,
  ⟨22,31,0,1⟩, ⟨23,4,0,1⟩, ⟨23,7,1,0⟩, ⟨23,9,0,1⟩, ⟨23,12,0,0⟩,
  ⟨23,19,0,0⟩, ⟨23,24,0,0⟩, ⟨23,30,0,1⟩, ⟨24,0,0,0⟩, ⟨24,2,1,1⟩,
  ⟨24,5,1,0⟩, ⟨24,8,0,1⟩, ⟨24,23,1,1⟩, ⟨25,1,0,0⟩, ⟨25,13,0,1⟩,
  ⟨25,16,0,0⟩, ⟨25,18,1,1⟩, ⟨25,21,0,0⟩, ⟨25,26,0,1⟩, ⟨25,29,0,0⟩,
  ⟨25,31,1,1⟩, ⟨26,6,1,1⟩, ⟨26,9,1,0⟩, ⟨26,11,0,1⟩, ⟨26,14,1,0⟩,
  ⟨26,17,0,0⟩, ⟨26,20,1,1⟩, ⟨26,24,1,1⟩, ⟨26,27,1,0⟩, ⟨26,30,0,0⟩,
  ⟨27,0,1,0⟩, ⟨27,2,0,1⟩, ⟨27,5,0,0⟩, ⟨27,10,0,1⟩, ⟨27,23,0,0⟩,
  ⟨28,1,0,1⟩, ⟨28,17,1,1⟩, ⟨28,31,0,1⟩, ⟨29,6,0,1⟩, ⟨29,9,0,0⟩,
  ⟨29,13,0,1⟩, ⟨29,16,0,0⟩, ⟨29,20,0,0⟩, ⟨29,24,0,1⟩, ⟨29,27,0,0⟩,
  ⟨29,30,0,1⟩, ⟨30,0,0,0⟩, ⟨30,2,1,1⟩, ⟨30,5,0,1⟩, ⟨30,8,1,1⟩,
  ⟨30,11,0,1⟩, ⟨30,14,1,0⟩, ⟨30,19,1,1⟩, ⟨30,22,0,0⟩, ⟨30,25,1,0⟩,
  ⟨30,28,0,0⟩, ⟨30,31,1,0⟩, ⟨31,1,0,0⟩, ⟨31,3,1,1⟩, ⟨31,6,1,0⟩,
  ⟨31,9,1,1⟩, ⟨31,12,1,0⟩, ⟨31,15,1,1⟩, ⟨31,18,1,0⟩, ⟨31,21,1,1⟩,
  ⟨31,24,1,0⟩, ⟨31,27,1,1⟩, ⟨31,30,1,0⟩]

theorem fourfold34_cert : cert 34 fourfold34 := by decide +kernel

theorem fourfold34_packing : IsPacking 34 (pieces fourfold34) ∧
    (((range 34) ×ˢ (range 34)) \ (pieces fourfold34).biUnion id).card=16 := by
  exact cert_sound fourfold34_cert

end A214294Finite

/-! The verified 34 by 34 square has 228 V-pentominoes and 16 holes. -/
namespace A214294Finite
set_option maxRecDepth 10000
open Finset OMA.S_oeis_a214294

theorem packing34 : ∃ F, IsPacking 34 F ∧ F.card=228 ∧
    (((range 34) ×ˢ (range 34)) \ F.biUnion id).card=16 :=
  ⟨pieces fourfold34,fourfold34_packing.1,count_of_cert fourfold34_cert,fourfold34_packing.2⟩

theorem sequence34 : 228 ≤ a 34 := accepted_length_le fourfold34_cert
end A214294Finite

/-! Exact canonical packing of the 36 by 36 board. -/
namespace A214294Finite
open Finset OMA.S_oeis_a214294

set_option maxRecDepth 20000
set_option maxHeartbeats 0

def fourfold36 : List Placement := [
  ⟨0,0,0,0⟩, ⟨0,1,1,1⟩, ⟨0,4,0,0⟩, ⟨0,7,0,1⟩, ⟨0,10,0,0⟩,
  ⟨0,13,0,1⟩, ⟨0,16,0,0⟩, ⟨0,19,0,1⟩, ⟨0,22,0,0⟩, ⟨0,25,0,1⟩,
  ⟨0,28,0,0⟩, ⟨0,30,1,1⟩, ⟨0,33,0,1⟩, ⟨1,5,0,1⟩, ⟨1,8,1,0⟩,
  ⟨1,11,0,1⟩, ⟨1,14,1,0⟩, ⟨1,17,0,1⟩, ⟨1,20,1,0⟩, ⟨1,23,0,1⟩,
  ⟨1,26,1,0⟩, ⟨1,29,0,0⟩, ⟨1,33,1,0⟩, ⟨2,4,1,1⟩, ⟨2,9,1,1⟩,
  ⟨2,12,1,0⟩, ⟨2,15,1,1⟩, ⟨2,18,1,0⟩, ⟨2,21,1,1⟩, ⟨2,24,1,0⟩,
  ⟨3,0,0,1⟩, ⟨3,3,0,0⟩, ⟨3,30,0,1⟩, ⟨4,1,1,0⟩, ⟨4,5,1,1⟩,
  ⟨4,8,1,0⟩, ⟨4,25,1,1⟩, ⟨4,28,0,1⟩, ⟨4,31,1,0⟩, ⟨4,33,0,1⟩,
  ⟨5,0,1,0⟩, ⟨5,4,0,0⟩, ⟨5,9,0,1⟩, ⟨5,12,0,0⟩, ⟨5,15,0,1⟩,
  ⟨5,18,0,0⟩, ⟨5,21,0,1⟩, ⟨5,24,0,0⟩, ⟨5,26,1,1⟩, ⟨5,29,1,0⟩,
  ⟨5,32,1,1⟩, ⟨6,13,0,1⟩, ⟨6,16,1,0⟩, ⟨6,19,0,0⟩, ⟨6,22,1,0⟩,
  ⟨7,1,1,1⟩, ⟨7,5,0,1⟩, ⟨7,8,0,0⟩, ⟨7,11,1,1⟩, ⟨7,14,1,0⟩,
  ⟨7,18,1,1⟩, ⟨7,21,1,0⟩, ⟨7,25,1,0⟩, ⟨7,33,1,1⟩, ⟨8,0,0,0⟩,
  ⟨8,4,0,1⟩, ⟨8,7,1,1⟩, ⟨8,10,0,0⟩, ⟨8,26,0,1⟩, ⟨8,29,0,0⟩,
  ⟨8,32,0,0⟩, ⟨9,2,1,1⟩, ⟨9,5,1,0⟩, ⟨9,15,1,1⟩, ⟨9,22,1,1⟩,
  ⟨9,28,1,1⟩, ⟨9,31,1,0⟩, ⟨10,1,0,0⟩, ⟨10,11,0,1⟩, ⟨10,14,0,0⟩,
  ⟨10,18,0,1⟩, ⟨10,21,0,0⟩, ⟨10,25,0,1⟩, ⟨10,33,0,1⟩, ⟨11,0,1,0⟩,
  ⟨11,6,1,1⟩, ⟨11,9,0,1⟩, ⟨11,12,1,0⟩, ⟨11,16,1,1⟩, ⟨11,19,1,0⟩,
  ⟨11,23,1,1⟩, ⟨11,26,1,0⟩, ⟨11,32,1,1⟩, ⟨12,2,0,1⟩, ⟨12,5,0,0⟩,
  ⟨12,7,1,1⟩, ⟨12,10,1,0⟩, ⟨12,15,0,0⟩, ⟨12,22,0,0⟩, ⟨12,28,0,1⟩,
  ⟨12,31,0,0⟩, ⟨13,1,1,1⟩, ⟨13,27,1,1⟩, ⟨13,33,1,1⟩, ⟨14,0,0,0⟩,
  ⟨14,6,1,0⟩, ⟨14,11,1,1⟩, ⟨14,14,1,0⟩, ⟨14,16,0,1⟩, ⟨14,19,0,0⟩,
  ⟨14,23,0,1⟩, ⟨14,26,0,0⟩, ⟨14,32,0,0⟩, ⟨15,2,1,1⟩, ⟨15,5,1,0⟩,
  ⟨15,7,0,1⟩, ⟨15,10,0,0⟩, ⟨15,15,0,1⟩, ⟨15,18,1,1⟩, ⟨15,21,0,1⟩,
  ⟨15,24,1,0⟩, ⟨15,28,1,1⟩, ⟨15,31,1,0⟩, ⟨16,1,0,0⟩, ⟨16,19,1,1⟩,
  ⟨16,22,1,0⟩, ⟨16,27,0,0⟩, ⟨16,33,0,1⟩, ⟨17,0,1,0⟩, ⟨17,6,1,1⟩,
  ⟨17,11,0,1⟩, ⟨17,14,0,0⟩, ⟨17,32,1,1⟩, ⟨18,2,0,1⟩, ⟨18,5,0,0⟩,
  ⟨18,9,0,1⟩, ⟨18,12,1,0⟩, ⟨18,15,0,0⟩, ⟨18,18,1,0⟩, ⟨18,23,1,1⟩,
  ⟨18,26,1,0⟩, ⟨18,28,0,1⟩, ⟨18,31,0,0⟩, ⟨19,1,1,1⟩, ⟨19,7,1,1⟩,
  ⟨19,10,1,0⟩, ⟨19,14,1,1⟩, ⟨19,17,1,0⟩, ⟨19,19,0,1⟩, ⟨19,22,0,0⟩,
  ⟨19,27,0,1⟩, ⟨19,33,1,1⟩, ⟨20,0,0,0⟩, ⟨20,6,0,0⟩, ⟨20,32,0,0⟩,
  ⟨21,2,1,1⟩, ⟨21,5,1,0⟩, ⟨21,11,1,1⟩, ⟨21,18,1,1⟩, ⟨21,23,0,1⟩,
  ⟨21,26,0,0⟩, ⟨21,28,1,1⟩, ⟨21,31,1,0⟩, ⟨22,1,0,0⟩, ⟨22,7,0,1⟩,
  ⟨22,10,0,0⟩, ⟨22,14,0,1⟩, ⟨22,17,0,0⟩, ⟨22,21,0,1⟩, ⟨22,24,1,0⟩,
  ⟨22,27,0,0⟩, ⟨22,33,0,1⟩, ⟨23,0,1,0⟩, ⟨23,8,1,0⟩, ⟨23,12,1,1⟩,
  ⟨23,15,1,0⟩, ⟨23,19,1,1⟩, ⟨23,22,1,0⟩, ⟨23,32,1,1⟩, ⟨24,2,0,1⟩,
  ⟨24,5,0,0⟩, ⟨24,11,0,0⟩, ⟨24,18,0,0⟩, ⟨24,28,0,1⟩, ⟨24,31,0,0⟩,
  ⟨25,1,1,1⟩, ⟨25,4,1,1⟩, ⟨25,7,1,0⟩, ⟨25,23,1,1⟩, ⟨25,26,0,0⟩,
  ⟨25,29,1,0⟩, ⟨25,33,1,1⟩, ⟨26,0,0,0⟩, ⟨26,8,0,1⟩, ⟨26,12,0,1⟩,
  ⟨26,15,0,0⟩, ⟨26,19,0,1⟩, ⟨26,22,0,0⟩, ⟨26,25,1,1⟩, ⟨26,28,1,0⟩,
  ⟨26,32,0,0⟩, ⟨27,11,0,1⟩, ⟨27,14,1,1⟩, ⟨27,17,0,1⟩, ⟨27,20,1,0⟩,
  ⟨28,1,0,0⟩, ⟨28,4,0,1⟩, ⟨28,7,0,0⟩, ⟨28,9,1,1⟩, ⟨28,12,1,0⟩,
  ⟨28,15,1,1⟩, ⟨28,18,1,0⟩, ⟨28,21,1,1⟩, ⟨28,24,1,0⟩, ⟨28,29,1,1⟩,
  ⟨28,33,0,1⟩, ⟨29,0,1,0⟩, ⟨29,2,0,1⟩, ⟨29,5,1,0⟩, ⟨29,8,0,0⟩,
  ⟨29,25,0,1⟩, ⟨29,28,0,0⟩, ⟨29,32,0,1⟩, ⟨30,3,1,0⟩, ⟨30,30,1,1⟩,
  ⟨30,33,1,0⟩, ⟨31,9,0,1⟩, ⟨31,12,0,0⟩, ⟨31,15,0,1⟩, ⟨31,18,0,0⟩,
  ⟨31,21,0,1⟩, ⟨31,24,0,0⟩, ⟨31,29,0,0⟩, ⟨32,0,0,1⟩, ⟨32,4,1,1⟩,
  ⟨32,7,0,1⟩, ⟨32,10,1,0⟩, ⟨32,13,0,1⟩, ⟨32,16,1,0⟩, ⟨32,19,0,1⟩,
  ⟨32,22,1,0⟩, ⟨32,25,0,1⟩, ⟨32,28,1,0⟩, ⟨33,0,1,0⟩, ⟨33,3,0,0⟩,
  ⟨33,5,1,1⟩, ⟨33,8,1,0⟩, ⟨33,11,1,1⟩, ⟨33,14,1,0⟩, ⟨33,17,1,1⟩,
  ⟨33,20,1,0⟩, ⟨33,23,1,1⟩, ⟨33,26,1,0⟩, ⟨33,29,1,1⟩, ⟨33,32,0,0⟩,
  ⟨33,33,1,1⟩]

theorem fourfold36_cert : cert 36 fourfold36 := by decide +kernel

theorem fourfold36_packing : IsPacking 36 (pieces fourfold36) ∧
    (((range 36) ×ˢ (range 36)) \ (pieces fourfold36).biUnion id).card=16 := by
  exact cert_sound fourfold36_cert

end A214294Finite

/-! The verified 36 by 36 square has 256 V-pentominoes and 16 holes. -/
namespace A214294Finite
set_option maxRecDepth 10000
open Finset OMA.S_oeis_a214294

theorem packing36 : ∃ F, IsPacking 36 F ∧ F.card=256 ∧
    (((range 36) ×ˢ (range 36)) \ F.biUnion id).card=16 :=
  ⟨pieces fourfold36,fourfold36_packing.1,count_of_cert fourfold36_cert,fourfold36_packing.2⟩

theorem sequence36 : 256 ≤ a 36 := accepted_length_le fourfold36_cert
end A214294Finite
