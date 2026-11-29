import Std

namespace TwoHeightPool
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

abbrev Label := Fin 33
abbrev Assignment := Label → Bool

/-- Published seed heights followed by the independently available second heights. -/
def options : Array (Int × Int) := #[
  (0, -180),
  (-34269, -34361),
  (-31003, -30770),
  (-29904, -29902),
  (-28804, -28828),
  (-27703, -27491),
  (-26601, -27087),
  (-25498, -18838),
  (-24429, -24426),
  (-23329, -23295),
  (-22228, -22253),
  (-21131, -20186),
  (-20030, -19055),
  (-18930, -18925),
  (-17819, -17794),
  (-16720, -16576),
  (-15620, -14618),
  (-14519, -15293),
  (-15373, -15376),
  (-14267, -14304),
  (-13162, -13088),
  (-12053, -13123),
  (-10948, -17134),
  (-9842, -9844),
  (-8747, -8772),
  (-7640, -7650),
  (-6534, -7887),
  (-5429, -80),
  (-4406, -4402),
  (-3300, -3275),
  (-2195, -2088),
  (-1091, -1204),
  (12, -4544)]

def height (i : Label) (b : Bool) : Int :=
  let pair := options[i.val]!
  if b then pair.2 else pair.1

def orientedArea (i j k : Label) (u v w : Bool) : Int :=
  ((j.val : Int) - i.val) * (height k w - height i u) -
  ((k.val : Int) - i.val) * (height j v - height i u)

def area (f : Assignment) (i j k : Label) : Int := orientedArea i j k (f i) (f j) (f k)

private def pairs (xs : List Label) : List (Label × Label) :=
  match xs with
  | [] => []
  | x :: rest => (rest.map fun y => (x,y)) ++ pairs rest

/-- Every three indices in the list's given order, exactly as 3-element subsequences. -/
def triples (xs : List Label) : List (Label × Label × Label) :=
  match xs with
  | [] => []
  | x :: rest => ((pairs rest).map fun yz => (x,yz)) ++ triples rest

/-- Seven distinct labels in cyclic order, with every cyclically ordered triple
having strictly positive signed double area. -/
def HasConvexSeven (f : Assignment) : Prop :=
  ∃ h : List Label, h.length = 7 ∧ h.Nodup ∧
    ∀ t ∈ triples h, 0 < area f t.1 t.2.1 t.2.2

def HasCollinearTriple (f : Assignment) : Prop :=
  ∃ i j k : Label, i < j ∧ j < k ∧ area f i j k = 0

private abbrev Cube := List (Label × Bool)
private def Matches (f : Assignment) : Cube → Prop
  | [] => True
  | (i,b) :: tail => f i = b ∧ Matches f tail

private def choices : Cube → Label → List Bool
  | [], _ => [false,true]
  | (j,b) :: tail, i => if i=j then [b] else choices tail i

private theorem mem_choices (f : Assignment) (i : Label) (cube : Cube) (h : Matches f cube) :
    f i ∈ choices cube i := by
  induction cube with
  | nil => cases f i <;> simp [choices]
  | cons q rest ih =>
    rcases q with ⟨j,b⟩
    by_cases hij : i=j
    · subst j
      simp [choices,h.1]
    · simpa [choices,hij] using ih h.2

private def everyChoice (cube : Cube) (i j k : Label) (check : Int → Bool) : Bool :=
  (choices cube i).all fun a => (choices cube j).all fun b =>
      (choices cube k).all fun c => check (orientedArea i j k a b c)

private theorem chosen (f : Assignment) {c : Cube} (h : Matches f c) (i j k : Label)
    (check : Int → Bool) (hc : everyChoice c i j k check = true) : check (area f i j k) = true := by
  have h1 := List.all_eq_true.mp hc (f i) (mem_choices f i c h)
  have h2 := List.all_eq_true.mp h1 (f j) (mem_choices f j c h)
  exact List.all_eq_true.mp h2 (f k) (mem_choices f k c h)

private def checkSeven (c : Cube) (h : List Label) : Bool :=
  (triples h).all fun t => everyChoice c t.1 t.2.1 t.2.2 (fun v => decide (0 < v))

private theorem seven (f : Assignment) (c : Cube) (h : List Label) (hm : Matches f c)
    (hl : h.length=7) (hd : h.Nodup) (hc : checkSeven c h = true) : HasConvexSeven f := by
  refine ⟨h,hl,hd,?_⟩
  intro t ht
  exact of_decide_eq_true (chosen f hm _ _ _ _ (List.all_eq_true.mp hc t ht))

private theorem collinear (f : Assignment) (c : Cube) (i j k : Label) (hm : Matches f c)
    (hij : i<j) (hjk : j<k) (hc : everyChoice c i j k (fun v => decide (v=0)) = true) :
    HasCollinearTriple f := by
  exact ⟨i,j,k,hij,hjk,of_decide_eq_true (chosen f hm _ _ _ _ hc)⟩

private theorem row00 (f : Assignment) (hm : Matches f [(7, true), (20, true)]) :
    HasCollinearTriple f ∨ HasConvexSeven f := by
  exact Or.inr (seven f _ [0, 7, 9, 20, 23, 25, 27] hm (by decide) (by decide) (by decide))

private theorem row01 (f : Assignment) (hm : Matches f [(7, true), (11, true)]) :
    HasCollinearTriple f ∨ HasConvexSeven f := by
  exact Or.inr (seven f _ [0, 7, 11, 13, 18, 24, 27] hm (by decide) (by decide) (by decide))

private theorem row02 (f : Assignment) (hm : Matches f [(7, true), (12, true)]) :
    HasCollinearTriple f ∨ HasConvexSeven f := by
  exact Or.inr (seven f _ [0, 7, 12, 13, 18, 24, 27] hm (by decide) (by decide) (by decide))

private theorem row03 (f : Assignment) (hm : Matches f [(6, true), (21, true)]) :
    HasCollinearTriple f ∨ HasConvexSeven f := by
  exact Or.inr (seven f _ [1, 21, 20, 17, 14, 8, 6] hm (by decide) (by decide) (by decide))

private theorem row04 (f : Assignment) (hm : Matches f [(6, true), (22, true)]) :
    HasCollinearTriple f ∨ HasConvexSeven f := by
  exact Or.inr (seven f _ [1, 22, 19, 17, 14, 8, 6] hm (by decide) (by decide) (by decide))

private theorem row05 (f : Assignment) (hm : Matches f [(6, true), (20, true)]) :
    HasCollinearTriple f ∨ HasConvexSeven f := by
  exact Or.inr (seven f _ [0, 2, 6, 20, 23, 25, 27] hm (by decide) (by decide) (by decide))

private theorem row06 (f : Assignment) (hm : Matches f [(21, false), (29, true)]) :
    HasCollinearTriple f ∨ HasConvexSeven f := by
  exact Or.inr (seven f _ [1, 28, 29, 25, 23, 21, 18] hm (by decide) (by decide) (by decide))

private theorem row07 (f : Assignment) (hm : Matches f [(22, false), (29, true)]) :
    HasCollinearTriple f ∨ HasConvexSeven f := by
  exact Or.inr (seven f _ [1, 28, 29, 25, 23, 22, 18] hm (by decide) (by decide) (by decide))

private theorem row08 (f : Assignment) (hm : Matches f [(21, false), (31, true)]) :
    HasCollinearTriple f ∨ HasConvexSeven f := by
  exact Or.inr (seven f _ [1, 31, 28, 25, 23, 21, 18] hm (by decide) (by decide) (by decide))

private theorem row09 (f : Assignment) (hm : Matches f [(22, false), (31, true)]) :
    HasCollinearTriple f ∨ HasConvexSeven f := by
  exact Or.inr (seven f _ [1, 31, 28, 25, 23, 22, 18] hm (by decide) (by decide) (by decide))

private theorem row10 (f : Assignment) (hm : Matches f [(2, true), (6, true)]) :
    HasCollinearTriple f ∨ HasConvexSeven f := by
  exact Or.inr (seven f _ [0, 2, 3, 6, 18, 24, 27] hm (by decide) (by decide) (by decide))

private theorem row11 (f : Assignment) (hm : Matches f [(6, true), (19, true)]) :
    HasCollinearTriple f ∨ HasConvexSeven f := by
  exact Or.inr (seven f _ [0, 3, 6, 18, 19, 28, 29] hm (by decide) (by decide) (by decide))

private theorem row12 (f : Assignment) (hm : Matches f [(11, false), (15, true)]) :
    HasCollinearTriple f ∨ HasConvexSeven f := by
  exact Or.inr (seven f _ [0, 2, 8, 11, 13, 14, 15] hm (by decide) (by decide) (by decide))

private theorem row13 (f : Assignment) (hm : Matches f [(11, false), (16, true)]) :
    HasCollinearTriple f ∨ HasConvexSeven f := by
  exact Or.inr (seven f _ [0, 2, 8, 11, 13, 14, 16] hm (by decide) (by decide) (by decide))

private theorem row14 (f : Assignment) (hm : Matches f [(15, true), (16, true)]) :
    HasCollinearTriple f ∨ HasConvexSeven f := by
  exact Or.inr (seven f _ [0, 2, 8, 13, 14, 15, 16] hm (by decide) (by decide) (by decide))

private theorem row15 (f : Assignment) (hm : Matches f [(2, true), (11, false)]) :
    HasCollinearTriple f ∨ HasConvexSeven f := by
  exact Or.inr (seven f _ [0, 2, 3, 8, 11, 13, 14] hm (by decide) (by decide) (by decide))

private theorem row16 (f : Assignment) (hm : Matches f [(2, true), (12, false)]) :
    HasCollinearTriple f ∨ HasConvexSeven f := by
  exact Or.inr (seven f _ [0, 2, 3, 8, 12, 13, 14] hm (by decide) (by decide) (by decide))

private theorem row17 (f : Assignment) (hm : Matches f [(4, true), (8, false), (12, false)]) :
    HasCollinearTriple f ∨ HasConvexSeven f := by
  exact Or.inl (collinear f _ 4 8 12 hm (by decide) (by decide) (by decide))

private theorem row18 (f : Assignment) (hm : Matches f [(8, true), (9, false), (11, false)]) :
    HasCollinearTriple f ∨ HasConvexSeven f := by
  exact Or.inr (seven f _ [0, 2, 8, 9, 11, 13, 14] hm (by decide) (by decide) (by decide))

private theorem row19 (f : Assignment) (hm : Matches f [(8, true), (9, false), (12, false)]) :
    HasCollinearTriple f ∨ HasConvexSeven f := by
  exact Or.inr (seven f _ [0, 2, 8, 9, 12, 13, 14] hm (by decide) (by decide) (by decide))

private theorem row20 (f : Assignment) (hm : Matches f [(5, false), (6, false), (9, true)]) :
    HasCollinearTriple f ∨ HasConvexSeven f := by
  exact Or.inl (collinear f _ 5 6 9 hm (by decide) (by decide) (by decide))

private theorem row21 (f : Assignment) (hm : Matches f [(5, true), (6, false), (11, false)]) :
    HasCollinearTriple f ∨ HasConvexSeven f := by
  exact Or.inr (seven f _ [0, 5, 6, 8, 11, 13, 14] hm (by decide) (by decide) (by decide))

private theorem row22 (f : Assignment) (hm : Matches f [(5, true), (7, false), (11, false)]) :
    HasCollinearTriple f ∨ HasConvexSeven f := by
  exact Or.inr (seven f _ [0, 5, 7, 8, 11, 13, 14] hm (by decide) (by decide) (by decide))

private theorem row23 (f : Assignment) (hm : Matches f [(3, false), (7, false), (9, true)]) :
    HasCollinearTriple f ∨ HasConvexSeven f := by
  exact Or.inl (collinear f _ 3 7 9 hm (by decide) (by decide) (by decide))

private theorem row24 (f : Assignment) (hm : Matches f [(11, true), (12, true), (21, true)]) :
    HasCollinearTriple f ∨ HasConvexSeven f := by
  exact Or.inr (seven f _ [1, 21, 20, 15, 12, 11, 2] hm (by decide) (by decide) (by decide))

private theorem row25 (f : Assignment) (hm : Matches f [(19, false), (20, false), (29, true)]) :
    HasCollinearTriple f ∨ HasConvexSeven f := by
  exact Or.inr (seven f _ [1, 28, 29, 25, 20, 19, 18] hm (by decide) (by decide) (by decide))

private theorem row26 (f : Assignment) (hm : Matches f [(19, false), (20, false), (31, true)]) :
    HasCollinearTriple f ∨ HasConvexSeven f := by
  exact Or.inr (seven f _ [1, 31, 28, 24, 20, 19, 18] hm (by decide) (by decide) (by decide))

private theorem row27 (f : Assignment) (hm : Matches f [(6, true), (11, true), (12, true)]) :
    HasCollinearTriple f ∨ HasConvexSeven f := by
  exact Or.inr (seven f _ [2, 6, 19, 20, 15, 12, 11] hm (by decide) (by decide) (by decide))

private theorem row28 (f : Assignment) (hm : Matches f [(6, true), (10, true), (11, false)]) :
    HasCollinearTriple f ∨ HasConvexSeven f := by
  exact Or.inr (seven f _ [1, 18, 17, 14, 11, 10, 6] hm (by decide) (by decide) (by decide))

private theorem row29 (f : Assignment) (hm : Matches f [(6, true), (10, true), (15, false)]) :
    HasCollinearTriple f ∨ HasConvexSeven f := by
  exact Or.inr (seven f _ [1, 18, 17, 15, 13, 10, 6] hm (by decide) (by decide) (by decide))

private theorem row30 (f : Assignment) (hm : Matches f [(6, true), (10, true), (16, false)]) :
    HasCollinearTriple f ∨ HasConvexSeven f := by
  exact Or.inr (seven f _ [1, 18, 17, 16, 13, 10, 6] hm (by decide) (by decide) (by decide))

private theorem row31 (f : Assignment) (hm : Matches f [(2, false), (10, true), (19, true)]) :
    HasCollinearTriple f ∨ HasConvexSeven f := by
  exact Or.inr (seven f _ [1, 19, 20, 10, 8, 3, 2] hm (by decide) (by decide) (by decide))

private theorem row32 (f : Assignment) (hm : Matches f [(9, false), (10, false), (15, true)]) :
    HasCollinearTriple f ∨ HasConvexSeven f := by
  exact Or.inr (seven f _ [0, 2, 8, 9, 10, 14, 15] hm (by decide) (by decide) (by decide))

private theorem row33 (f : Assignment) (hm : Matches f [(9, false), (10, false), (16, true)]) :
    HasCollinearTriple f ∨ HasConvexSeven f := by
  exact Or.inr (seven f _ [0, 2, 8, 9, 10, 14, 16] hm (by decide) (by decide) (by decide))

private theorem row34 (f : Assignment) (hm : Matches f [(2, false), (3, true), (7, false)]) :
    HasCollinearTriple f ∨ HasConvexSeven f := by
  exact Or.inl (collinear f _ 2 3 7 hm (by decide) (by decide) (by decide))

private theorem row35 (f : Assignment) (hm : Matches f [(4, false), (5, false), (14, true)]) :
    HasCollinearTriple f ∨ HasConvexSeven f := by
  exact Or.inl (collinear f _ 4 5 14 hm (by decide) (by decide) (by decide))

private theorem row36 (f : Assignment) (hm : Matches f [(2, true), (9, false), (10, false)]) :
    HasCollinearTriple f ∨ HasConvexSeven f := by
  exact Or.inr (seven f _ [0, 2, 3, 8, 9, 10, 14] hm (by decide) (by decide) (by decide))

private theorem row37 (f : Assignment) (hm : Matches f [(5, true), (7, false), (16, true)]) :
    HasCollinearTriple f ∨ HasConvexSeven f := by
  exact Or.inr (seven f _ [0, 5, 7, 8, 10, 14, 16] hm (by decide) (by decide) (by decide))

private theorem row38 (f : Assignment) (hm : Matches f [(5, true), (11, true), (12, true)]) :
    HasCollinearTriple f ∨ HasConvexSeven f := by
  exact Or.inr (seven f _ [1, 18, 14, 12, 11, 5, 4] hm (by decide) (by decide) (by decide))

private theorem row39 (f : Assignment) (hm : Matches f [(5, true), (6, false), (12, false)]) :
    HasCollinearTriple f ∨ HasConvexSeven f := by
  exact Or.inr (seven f _ [0, 5, 6, 8, 12, 13, 14] hm (by decide) (by decide) (by decide))

private theorem row40 (f : Assignment) (hm : Matches f [(5, true), (7, false), (12, false)]) :
    HasCollinearTriple f ∨ HasConvexSeven f := by
  exact Or.inr (seven f _ [0, 5, 7, 8, 12, 13, 14] hm (by decide) (by decide) (by decide))

private theorem row41 (f : Assignment) (hm : Matches f [(3, false), (4, false), (5, false), (6, false)]) :
    HasCollinearTriple f ∨ HasConvexSeven f := by
  exact Or.inr (seven f _ [0, 2, 3, 4, 5, 6, 7] hm (by decide) (by decide) (by decide))

private theorem row42 (f : Assignment) (hm : Matches f [(4, true), (8, false), (9, false), (10, false)]) :
    HasCollinearTriple f ∨ HasConvexSeven f := by
  exact Or.inr (seven f _ [0, 2, 4, 8, 9, 10, 14] hm (by decide) (by decide) (by decide))

private theorem row43 (f : Assignment) (hm : Matches f [(7, true), (9, true), (10, false), (11, false)]) :
    HasCollinearTriple f ∨ HasConvexSeven f := by
  exact Or.inr (seven f _ [0, 7, 9, 10, 11, 13, 14] hm (by decide) (by decide) (by decide))

private theorem row44 (f : Assignment) (hm : Matches f [(4, true), (6, false), (7, false), (21, true)]) :
    HasCollinearTriple f ∨ HasConvexSeven f := by
  exact Or.inr (seven f _ [1, 21, 18, 8, 7, 6, 4] hm (by decide) (by decide) (by decide))

private theorem row45 (f : Assignment) (hm : Matches f [(4, true), (5, false), (7, false), (29, true)]) :
    HasCollinearTriple f ∨ HasConvexSeven f := by
  exact Or.inr (seven f _ [1, 28, 29, 8, 7, 5, 4] hm (by decide) (by decide) (by decide))

private theorem row46 (f : Assignment) (hm : Matches f [(4, true), (5, false), (7, false), (31, true)]) :
    HasCollinearTriple f ∨ HasConvexSeven f := by
  exact Or.inr (seven f _ [1, 31, 30, 8, 7, 5, 4] hm (by decide) (by decide) (by decide))

private theorem row47 (f : Assignment) (hm : Matches f [(4, true), (5, false), (7, false), (32, true)]) :
    HasCollinearTriple f ∨ HasConvexSeven f := by
  exact Or.inr (seven f _ [1, 32, 18, 8, 7, 5, 4] hm (by decide) (by decide) (by decide))

private theorem row48 (f : Assignment) (hm : Matches f [(6, true), (15, false), (21, false), (32, true)]) :
    HasCollinearTriple f ∨ HasConvexSeven f := by
  exact Or.inr (seven f _ [1, 32, 21, 15, 14, 8, 6] hm (by decide) (by decide) (by decide))

private theorem row49 (f : Assignment) (hm : Matches f [(6, true), (16, false), (22, false), (32, true)]) :
    HasCollinearTriple f ∨ HasConvexSeven f := by
  exact Or.inr (seven f _ [1, 32, 22, 16, 14, 8, 6] hm (by decide) (by decide) (by decide))

private theorem row50 (f : Assignment) (hm : Matches f [(2, false), (6, true), (19, false), (20, false)]) :
    HasCollinearTriple f ∨ HasConvexSeven f := by
  exact Or.inr (seven f _ [2, 6, 19, 20, 23, 8, 3] hm (by decide) (by decide) (by decide))

private theorem row51 (f : Assignment) (hm : Matches f [(4, true), (5, false), (7, false), (10, true)]) :
    HasCollinearTriple f ∨ HasConvexSeven f := by
  exact Or.inr (seven f _ [1, 18, 10, 9, 7, 5, 4] hm (by decide) (by decide) (by decide))

private theorem row52 (f : Assignment) (hm : Matches f [(2, true), (4, false), (5, false), (6, false)]) :
    HasCollinearTriple f ∨ HasConvexSeven f := by
  exact Or.inr (seven f _ [0, 2, 3, 4, 5, 6, 7] hm (by decide) (by decide) (by decide))

private theorem row53 (f : Assignment) (hm : Matches f [(4, true), (5, false), (6, false), (20, false), (21, false)]) :
    HasCollinearTriple f ∨ HasConvexSeven f := by
  exact Or.inr (seven f _ [4, 18, 20, 21, 8, 6, 5] hm (by decide) (by decide) (by decide))

private theorem row54 (f : Assignment) (hm : Matches f [(4, true), (5, false), (6, false), (18, false), (20, false)]) :
    HasCollinearTriple f ∨ HasConvexSeven f := by
  exact Or.inr (seven f _ [4, 18, 20, 23, 8, 6, 5] hm (by decide) (by decide) (by decide))

private theorem row55 (f : Assignment) (hm : Matches f [(3, false), (5, false), (6, false), (7, false), (11, true)]) :
    HasCollinearTriple f ∨ HasConvexSeven f := by
  exact Or.inr (seven f _ [0, 2, 3, 5, 6, 7, 11] hm (by decide) (by decide) (by decide))

private theorem row56 (f : Assignment) (hm : Matches f [(3, false), (5, false), (6, false), (7, false), (12, true)]) :
    HasCollinearTriple f ∨ HasConvexSeven f := by
  exact Or.inr (seven f _ [0, 2, 3, 5, 6, 7, 12] hm (by decide) (by decide) (by decide))

private theorem row57 (f : Assignment) (hm : Matches f [(5, true), (9, false), (10, false), (14, true), (15, false)]) :
    HasCollinearTriple f ∨ HasConvexSeven f := by
  exact Or.inr (seven f _ [2, 8, 9, 10, 15, 14, 5] hm (by decide) (by decide) (by decide))

private theorem row58 (f : Assignment) (hm : Matches f [(5, true), (14, true), (15, false), (20, false), (21, false)]) :
    HasCollinearTriple f ∨ HasConvexSeven f := by
  exact Or.inr (seven f _ [2, 18, 20, 21, 15, 14, 5] hm (by decide) (by decide) (by decide))

private theorem row59 (f : Assignment) (hm : Matches f [(2, false), (7, false), (14, true), (20, false), (21, false)]) :
    HasCollinearTriple f ∨ HasConvexSeven f := by
  exact Or.inr (seven f _ [2, 18, 20, 21, 17, 14, 7] hm (by decide) (by decide) (by decide))

private theorem row60 (f : Assignment) (hm : Matches f [(2, false), (3, true), (5, false), (11, false), (12, false), (16, false)]) :
    HasCollinearTriple f ∨ HasConvexSeven f := by
  exact Or.inr (seven f _ [2, 8, 11, 12, 16, 5, 3] hm (by decide) (by decide) (by decide))

private theorem row61 (f : Assignment) (hm : Matches f [(2, false), (7, false), (9, false), (10, false), (14, true), (15, false)]) :
    HasCollinearTriple f ∨ HasConvexSeven f := by
  exact Or.inr (seven f _ [2, 8, 9, 10, 15, 14, 7] hm (by decide) (by decide) (by decide))

private theorem row62 (f : Assignment) (hm : Matches f [(2, false), (7, false), (9, false), (10, false), (14, true), (16, false)]) :
    HasCollinearTriple f ∨ HasConvexSeven f := by
  exact Or.inr (seven f _ [2, 8, 9, 10, 16, 14, 7] hm (by decide) (by decide) (by decide))

/-- Every independent assignment of the 33 binary heights has a collinear triple or a
strictly convex seven in cyclic order. This applies to the specific integer table above. -/
theorem two_height_pool (f : Assignment) : HasCollinearTriple f ∨ HasConvexSeven f := by
  cases h6 : f 6 with
  | false =>
    cases h5 : f 5 with
    | false =>
      cases h7 : f 7 with
      | false =>
        cases h4 : f 4 with
        | false =>
          cases h2 : f 2 with
          | false =>
            cases h9 : f 9 with
            | false =>
              cases h11 : f 11 with
              | false =>
                cases h16 : f 16 with
                | false =>
                  cases h10 : f 10 with
                  | false =>
                    cases h3 : f 3 with
                    | false =>
                      exact row41 f ⟨h3, h4, h5, h6, True.intro⟩
                    | true =>
                      exact row34 f ⟨h2, h3, h7, True.intro⟩
                  | true =>
                    cases h3 : f 3 with
                    | false =>
                      exact row41 f ⟨h3, h4, h5, h6, True.intro⟩
                    | true =>
                      exact row34 f ⟨h2, h3, h7, True.intro⟩
                | true =>
                  exact row13 f ⟨h11, h16, True.intro⟩
              | true =>
                cases h10 : f 10 with
                | false =>
                  cases h21 : f 21 with
                  | false =>
                    cases h3 : f 3 with
                    | false =>
                      exact row41 f ⟨h3, h4, h5, h6, True.intro⟩
                    | true =>
                      exact row34 f ⟨h2, h3, h7, True.intro⟩
                  | true =>
                    cases h3 : f 3 with
                    | false =>
                      exact row41 f ⟨h3, h4, h5, h6, True.intro⟩
                    | true =>
                      exact row34 f ⟨h2, h3, h7, True.intro⟩
                | true =>
                  cases h21 : f 21 with
                  | false =>
                    cases h3 : f 3 with
                    | false =>
                      exact row41 f ⟨h3, h4, h5, h6, True.intro⟩
                    | true =>
                      exact row34 f ⟨h2, h3, h7, True.intro⟩
                  | true =>
                    cases h3 : f 3 with
                    | false =>
                      exact row41 f ⟨h3, h4, h5, h6, True.intro⟩
                    | true =>
                      exact row34 f ⟨h2, h3, h7, True.intro⟩
            | true =>
              exact row20 f ⟨h5, h6, h9, True.intro⟩
          | true =>
            exact row52 f ⟨h2, h4, h5, h6, True.intro⟩
        | true =>
          cases h9 : f 9 with
          | false =>
            cases h2 : f 2 with
            | false =>
              cases h10 : f 10 with
              | false =>
                cases h21 : f 21 with
                | false =>
                  cases h11 : f 11 with
                  | false =>
                    cases h16 : f 16 with
                    | false =>
                      cases h20 : f 20 with
                      | false =>
                        exact row53 f ⟨h4, h5, h6, h20, h21, True.intro⟩
                      | true =>
                        cases h8 : f 8 with
                        | false =>
                          exact row42 f ⟨h4, h8, h9, h10, True.intro⟩
                        | true =>
                          exact row18 f ⟨h8, h9, h11, True.intro⟩
                    | true =>
                      exact row13 f ⟨h11, h16, True.intro⟩
                  | true =>
                    cases h20 : f 20 with
                    | false =>
                      exact row53 f ⟨h4, h5, h6, h20, h21, True.intro⟩
                    | true =>
                      cases h29 : f 29 with
                      | false =>
                        cases h31 : f 31 with
                        | false =>
                          cases h15 : f 15 with
                          | false =>
                            cases h8 : f 8 with
                            | false =>
                              exact row42 f ⟨h4, h8, h9, h10, True.intro⟩
                            | true =>
                              cases h3 : f 3 with
                              | false =>
                                exact row55 f ⟨h3, h5, h6, h7, h11, True.intro⟩
                              | true =>
                                exact row34 f ⟨h2, h3, h7, True.intro⟩
                          | true =>
                            exact row32 f ⟨h9, h10, h15, True.intro⟩
                        | true =>
                          exact row08 f ⟨h21, h31, True.intro⟩
                      | true =>
                        exact row06 f ⟨h21, h29, True.intro⟩
                | true =>
                  exact row44 f ⟨h4, h6, h7, h21, True.intro⟩
              | true =>
                exact row51 f ⟨h4, h5, h7, h10, True.intro⟩
            | true =>
              cases h11 : f 11 with
              | false =>
                exact row15 f ⟨h2, h11, True.intro⟩
              | true =>
                cases h21 : f 21 with
                | false =>
                  cases h10 : f 10 with
                  | false =>
                    exact row36 f ⟨h2, h9, h10, True.intro⟩
                  | true =>
                    exact row51 f ⟨h4, h5, h7, h10, True.intro⟩
                | true =>
                  exact row44 f ⟨h4, h6, h7, h21, True.intro⟩
          | true =>
            exact row20 f ⟨h5, h6, h9, True.intro⟩
      | true =>
        cases h11 : f 11 with
        | false =>
          cases h9 : f 9 with
          | false =>
            cases h4 : f 4 with
            | false =>
              cases h2 : f 2 with
              | false =>
                cases h16 : f 16 with
                | false =>
                  cases h20 : f 20 with
                  | false =>
                    cases h12 : f 12 with
                    | false =>
                      cases h29 : f 29 with
                      | false =>
                        cases h31 : f 31 with
                        | false =>
                          cases h15 : f 15 with
                          | false =>
                            cases h8 : f 8 with
                            | false =>
                              cases h3 : f 3 with
                              | false =>
                                exact row41 f ⟨h3, h4, h5, h6, True.intro⟩
                              | true =>
                                exact row60 f ⟨h2, h3, h5, h11, h12, h16, True.intro⟩
                            | true =>
                              exact row18 f ⟨h8, h9, h11, True.intro⟩
                          | true =>
                            exact row12 f ⟨h11, h15, True.intro⟩
                        | true =>
                          cases h15 : f 15 with
                          | false =>
                            cases h8 : f 8 with
                            | false =>
                              cases h19 : f 19 with
                              | false =>
                                exact row26 f ⟨h19, h20, h31, True.intro⟩
                              | true =>
                                cases h3 : f 3 with
                                | false =>
                                  exact row41 f ⟨h3, h4, h5, h6, True.intro⟩
                                | true =>
                                  exact row60 f ⟨h2, h3, h5, h11, h12, h16, True.intro⟩
                            | true =>
                              exact row18 f ⟨h8, h9, h11, True.intro⟩
                          | true =>
                            exact row12 f ⟨h11, h15, True.intro⟩
                      | true =>
                        cases h31 : f 31 with
                        | false =>
                          cases h15 : f 15 with
                          | false =>
                            cases h8 : f 8 with
                            | false =>
                              cases h19 : f 19 with
                              | false =>
                                exact row25 f ⟨h19, h20, h29, True.intro⟩
                              | true =>
                                cases h3 : f 3 with
                                | false =>
                                  exact row41 f ⟨h3, h4, h5, h6, True.intro⟩
                                | true =>
                                  exact row60 f ⟨h2, h3, h5, h11, h12, h16, True.intro⟩
                            | true =>
                              exact row18 f ⟨h8, h9, h11, True.intro⟩
                          | true =>
                            exact row12 f ⟨h11, h15, True.intro⟩
                        | true =>
                          cases h19 : f 19 with
                          | false =>
                            exact row25 f ⟨h19, h20, h29, True.intro⟩
                          | true =>
                            cases h21 : f 21 with
                            | false =>
                              exact row06 f ⟨h21, h29, True.intro⟩
                            | true =>
                              cases h22 : f 22 with
                              | false =>
                                exact row07 f ⟨h22, h29, True.intro⟩
                              | true =>
                                cases h15 : f 15 with
                                | false =>
                                  cases h8 : f 8 with
                                  | false =>
                                    cases h3 : f 3 with
                                    | false =>
                                      exact row41 f ⟨h3, h4, h5, h6, True.intro⟩
                                    | true =>
                                      exact row60 f ⟨h2, h3, h5, h11, h12, h16, True.intro⟩
                                  | true =>
                                    exact row18 f ⟨h8, h9, h11, True.intro⟩
                                | true =>
                                  exact row12 f ⟨h11, h15, True.intro⟩
                    | true =>
                      exact row02 f ⟨h7, h12, True.intro⟩
                  | true =>
                    exact row00 f ⟨h7, h20, True.intro⟩
                | true =>
                  exact row13 f ⟨h11, h16, True.intro⟩
              | true =>
                exact row15 f ⟨h2, h11, True.intro⟩
            | true =>
              cases h20 : f 20 with
              | false =>
                cases h12 : f 12 with
                | false =>
                  cases h2 : f 2 with
                  | false =>
                    cases h16 : f 16 with
                    | false =>
                      cases h8 : f 8 with
                      | false =>
                        exact row17 f ⟨h4, h8, h12, True.intro⟩
                      | true =>
                        exact row18 f ⟨h8, h9, h11, True.intro⟩
                    | true =>
                      exact row13 f ⟨h11, h16, True.intro⟩
                  | true =>
                    exact row15 f ⟨h2, h11, True.intro⟩
                | true =>
                  exact row02 f ⟨h7, h12, True.intro⟩
              | true =>
                exact row00 f ⟨h7, h20, True.intro⟩
          | true =>
            exact row20 f ⟨h5, h6, h9, True.intro⟩
        | true =>
          exact row01 f ⟨h7, h11, True.intro⟩
    | true =>
      cases h7 : f 7 with
      | false =>
        cases h9 : f 9 with
        | false =>
          cases h11 : f 11 with
          | false =>
            exact row21 f ⟨h5, h6, h11, True.intro⟩
          | true =>
            cases h10 : f 10 with
            | false =>
              cases h12 : f 12 with
              | false =>
                exact row39 f ⟨h5, h6, h12, True.intro⟩
              | true =>
                exact row38 f ⟨h5, h11, h12, True.intro⟩
            | true =>
              cases h12 : f 12 with
              | false =>
                exact row39 f ⟨h5, h6, h12, True.intro⟩
              | true =>
                exact row38 f ⟨h5, h11, h12, True.intro⟩
        | true =>
          cases h11 : f 11 with
          | false =>
            exact row21 f ⟨h5, h6, h11, True.intro⟩
          | true =>
            cases h21 : f 21 with
            | false =>
              cases h12 : f 12 with
              | false =>
                exact row39 f ⟨h5, h6, h12, True.intro⟩
              | true =>
                exact row38 f ⟨h5, h11, h12, True.intro⟩
            | true =>
              cases h12 : f 12 with
              | false =>
                exact row39 f ⟨h5, h6, h12, True.intro⟩
              | true =>
                exact row24 f ⟨h11, h12, h21, True.intro⟩
      | true =>
        cases h11 : f 11 with
        | false =>
          exact row21 f ⟨h5, h6, h11, True.intro⟩
        | true =>
          exact row01 f ⟨h7, h11, True.intro⟩
  | true =>
    cases h7 : f 7 with
    | false =>
      cases h5 : f 5 with
      | false =>
        cases h2 : f 2 with
        | false =>
          cases h10 : f 10 with
          | false =>
            cases h9 : f 9 with
            | false =>
              cases h21 : f 21 with
              | false =>
                cases h16 : f 16 with
                | false =>
                  cases h4 : f 4 with
                  | false =>
                    cases h20 : f 20 with
                    | false =>
                      cases h22 : f 22 with
                      | false =>
                        cases h19 : f 19 with
                        | false =>
                          exact row50 f ⟨h2, h6, h19, h20, True.intro⟩
                        | true =>
                          exact row11 f ⟨h6, h19, True.intro⟩
                      | true =>
                        exact row04 f ⟨h6, h22, True.intro⟩
                    | true =>
                      exact row05 f ⟨h6, h20, True.intro⟩
                  | true =>
                    cases h20 : f 20 with
                    | false =>
                      cases h22 : f 22 with
                      | false =>
                        cases h29 : f 29 with
                        | false =>
                          cases h31 : f 31 with
                          | false =>
                            cases h11 : f 11 with
                            | false =>
                              cases h15 : f 15 with
                              | false =>
                                cases h8 : f 8 with
                                | false =>
                                  exact row42 f ⟨h4, h8, h9, h10, True.intro⟩
                                | true =>
                                  exact row18 f ⟨h8, h9, h11, True.intro⟩
                              | true =>
                                exact row12 f ⟨h11, h15, True.intro⟩
                            | true =>
                              cases h8 : f 8 with
                              | false =>
                                exact row42 f ⟨h4, h8, h9, h10, True.intro⟩
                              | true =>
                                cases h15 : f 15 with
                                | false =>
                                  cases h32 : f 32 with
                                  | false =>
                                    cases h14 : f 14 with
                                    | false =>
                                      cases h19 : f 19 with
                                      | false =>
                                        exact row50 f ⟨h2, h6, h19, h20, True.intro⟩
                                      | true =>
                                        exact row11 f ⟨h6, h19, True.intro⟩
                                    | true =>
                                      exact row59 f ⟨h2, h7, h14, h20, h21, True.intro⟩
                                  | true =>
                                    exact row47 f ⟨h4, h5, h7, h32, True.intro⟩
                                | true =>
                                  exact row32 f ⟨h9, h10, h15, True.intro⟩
                          | true =>
                            exact row08 f ⟨h21, h31, True.intro⟩
                        | true =>
                          exact row06 f ⟨h21, h29, True.intro⟩
                      | true =>
                        exact row04 f ⟨h6, h22, True.intro⟩
                    | true =>
                      exact row05 f ⟨h6, h20, True.intro⟩
                | true =>
                  exact row33 f ⟨h9, h10, h16, True.intro⟩
              | true =>
                exact row03 f ⟨h6, h21, True.intro⟩
            | true =>
              cases h21 : f 21 with
              | false =>
                cases h20 : f 20 with
                | false =>
                  cases h4 : f 4 with
                  | false =>
                    cases h22 : f 22 with
                    | false =>
                      cases h19 : f 19 with
                      | false =>
                        exact row50 f ⟨h2, h6, h19, h20, True.intro⟩
                      | true =>
                        exact row11 f ⟨h6, h19, True.intro⟩
                    | true =>
                      exact row04 f ⟨h6, h22, True.intro⟩
                  | true =>
                    cases h22 : f 22 with
                    | false =>
                      cases h29 : f 29 with
                      | false =>
                        cases h31 : f 31 with
                        | false =>
                          cases h11 : f 11 with
                          | false =>
                            cases h16 : f 16 with
                            | false =>
                              cases h3 : f 3 with
                              | false =>
                                exact row23 f ⟨h3, h7, h9, True.intro⟩
                              | true =>
                                exact row34 f ⟨h2, h3, h7, True.intro⟩
                            | true =>
                              exact row13 f ⟨h11, h16, True.intro⟩
                          | true =>
                            cases h32 : f 32 with
                            | false =>
                              cases h19 : f 19 with
                              | false =>
                                exact row50 f ⟨h2, h6, h19, h20, True.intro⟩
                              | true =>
                                exact row11 f ⟨h6, h19, True.intro⟩
                            | true =>
                              exact row47 f ⟨h4, h5, h7, h32, True.intro⟩
                        | true =>
                          exact row08 f ⟨h21, h31, True.intro⟩
                      | true =>
                        exact row06 f ⟨h21, h29, True.intro⟩
                    | true =>
                      exact row04 f ⟨h6, h22, True.intro⟩
                | true =>
                  exact row05 f ⟨h6, h20, True.intro⟩
              | true =>
                exact row03 f ⟨h6, h21, True.intro⟩
          | true =>
            cases h11 : f 11 with
            | false =>
              exact row28 f ⟨h6, h10, h11, True.intro⟩
            | true =>
              cases h21 : f 21 with
              | false =>
                cases h4 : f 4 with
                | false =>
                  cases h20 : f 20 with
                  | false =>
                    cases h19 : f 19 with
                    | false =>
                      exact row50 f ⟨h2, h6, h19, h20, True.intro⟩
                    | true =>
                      exact row11 f ⟨h6, h19, True.intro⟩
                  | true =>
                    exact row05 f ⟨h6, h20, True.intro⟩
                | true =>
                  exact row51 f ⟨h4, h5, h7, h10, True.intro⟩
              | true =>
                exact row03 f ⟨h6, h21, True.intro⟩
        | true =>
          exact row10 f ⟨h2, h6, True.intro⟩
      | true =>
        cases h10 : f 10 with
        | false =>
          cases h9 : f 9 with
          | false =>
            cases h2 : f 2 with
            | false =>
              cases h21 : f 21 with
              | false =>
                cases h15 : f 15 with
                | false =>
                  cases h20 : f 20 with
                  | false =>
                    cases h11 : f 11 with
                    | false =>
                      exact row22 f ⟨h5, h7, h11, True.intro⟩
                    | true =>
                      cases h12 : f 12 with
                      | false =>
                        exact row40 f ⟨h5, h7, h12, True.intro⟩
                      | true =>
                        exact row27 f ⟨h6, h11, h12, True.intro⟩
                  | true =>
                    exact row05 f ⟨h6, h20, True.intro⟩
                | true =>
                  exact row32 f ⟨h9, h10, h15, True.intro⟩
              | true =>
                exact row03 f ⟨h6, h21, True.intro⟩
            | true =>
              exact row10 f ⟨h2, h6, True.intro⟩
          | true =>
            cases h21 : f 21 with
            | false =>
              cases h20 : f 20 with
              | false =>
                cases h2 : f 2 with
                | false =>
                  cases h11 : f 11 with
                  | false =>
                    exact row22 f ⟨h5, h7, h11, True.intro⟩
                  | true =>
                    cases h22 : f 22 with
                    | false =>
                      cases h19 : f 19 with
                      | false =>
                        exact row50 f ⟨h2, h6, h19, h20, True.intro⟩
                      | true =>
                        exact row11 f ⟨h6, h19, True.intro⟩
                    | true =>
                      exact row04 f ⟨h6, h22, True.intro⟩
                | true =>
                  exact row10 f ⟨h2, h6, True.intro⟩
              | true =>
                exact row05 f ⟨h6, h20, True.intro⟩
            | true =>
              exact row03 f ⟨h6, h21, True.intro⟩
        | true =>
          cases h11 : f 11 with
          | false =>
            exact row22 f ⟨h5, h7, h11, True.intro⟩
          | true =>
            cases h21 : f 21 with
            | false =>
              cases h20 : f 20 with
              | false =>
                cases h2 : f 2 with
                | false =>
                  cases h19 : f 19 with
                  | false =>
                    exact row50 f ⟨h2, h6, h19, h20, True.intro⟩
                  | true =>
                    exact row11 f ⟨h6, h19, True.intro⟩
                | true =>
                  exact row10 f ⟨h2, h6, True.intro⟩
              | true =>
                exact row05 f ⟨h6, h20, True.intro⟩
            | true =>
              exact row03 f ⟨h6, h21, True.intro⟩
    | true =>
      cases h11 : f 11 with
      | false =>
        cases h10 : f 10 with
        | false =>
          cases h9 : f 9 with
          | false =>
            cases h20 : f 20 with
            | false =>
              cases h2 : f 2 with
              | false =>
                cases h15 : f 15 with
                | false =>
                  cases h21 : f 21 with
                  | false =>
                    cases h12 : f 12 with
                    | false =>
                      cases h22 : f 22 with
                      | false =>
                        cases h19 : f 19 with
                        | false =>
                          exact row50 f ⟨h2, h6, h19, h20, True.intro⟩
                        | true =>
                          exact row11 f ⟨h6, h19, True.intro⟩
                      | true =>
                        exact row04 f ⟨h6, h22, True.intro⟩
                    | true =>
                      exact row02 f ⟨h7, h12, True.intro⟩
                  | true =>
                    exact row03 f ⟨h6, h21, True.intro⟩
                | true =>
                  exact row12 f ⟨h11, h15, True.intro⟩
              | true =>
                exact row10 f ⟨h2, h6, True.intro⟩
            | true =>
              exact row00 f ⟨h7, h20, True.intro⟩
          | true =>
            exact row43 f ⟨h7, h9, h10, h11, True.intro⟩
        | true =>
          exact row28 f ⟨h6, h10, h11, True.intro⟩
      | true =>
        exact row01 f ⟨h7, h11, True.intro⟩

/-- Under general position, every one of the binary placements has a strict seven witness. -/
theorem general_position (f : Assignment) (hg : ¬ HasCollinearTriple f) : HasConvexSeven f :=
  (two_height_pool f).resolve_left hg

#print axioms two_height_pool
#print axioms general_position

end TwoHeightPool
