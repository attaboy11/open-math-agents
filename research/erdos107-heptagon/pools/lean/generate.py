"""Generate the standalone Lean source from the public 63-cube certificate."""
import json
from collections import Counter
from pathlib import Path

P=Path(__file__).parent
data=json.loads((P.parent/'core-2.json').read_text());rows=data['clauses']
def flag(k):return 'true' if k else 'false'
def ls(xs):return '['+', '.join(str(v) for v in xs)+']'
opts=',\n  '.join('('+str(a)+', '+str(b)+')' for a,b in data['options'])
init='''import Std

namespace TwoHeightPool
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

abbrev Label := Fin 33
abbrev Assignment := Label → Bool

/-- Published seed heights followed by the independently available second heights. -/
def options : Array (Int × Int) := #[
  '''+opts+''']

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

'''
chunks=[init];name=lambda i:f'row{i:02}'
terms=[]
for m,r in enumerate(rows):
 t=tuple(sorted(map(tuple,r['clause'])));terms.append((m,t))
 c=ls([f'({i}, {flag(k)})' for i,k in t])
 chunks.append(f'private theorem {name(m)} (f : Assignment) (hm : Matches f {c}) :\n    HasCollinearTriple f ∨ HasConvexSeven f := by\n')
 if 'ccw' in r:chunks.append(f'  exact Or.inr (seven f _ {ls(r["ccw"])} hm (by decide) (by decide) (by decide))\n\n')
 else:
  a,b,c=sorted(r['collinear'])
  chunks.append(f'  exact Or.inl (collinear f _ {a} {b} {c} hm (by decide) (by decide) (by decide))\n\n')
chunks.append('''/-- Every independent assignment of the 33 binary heights has a collinear triple or a
strictly convex seven in cyclic order. This applies to the specific integer table above. -/
theorem two_height_pool (f : Assignment) : HasCollinearTriple f ∨ HasConvexSeven f := by
''')
nodes=0
def tree(items,level):
 global nodes
 nodes+=1
 space='  '*level
 for m,t in items:
  if not t:
   hs=[f'h{i}' for i,k in terms[m][1]]
   chunks.append(space+f'exact {name(m)} f ⟨'+', '.join([*hs,'True.intro'])+'⟩\n');return
 counts=Counter(j for m,t in items for j,k in t)
 j=counts.most_common(1)[0][0]
 chunks.append(space+f'cases h{j} : f {j} with\n')
 for k in range(2):
  chunks.append(space+f'| {flag(k)} =>\n')
  tree([(m,tuple((a,b) for a,b in t if a!=j)) for m,t in items if not any(a==j and b!=k for a,b in t)],level+1)
tree(terms,1)
chunks.append('''
/-- Under general position, every one of the binary placements has a strict seven witness. -/
theorem general_position (f : Assignment) (hg : ¬ HasCollinearTriple f) : HasConvexSeven f :=
  (two_height_pool f).resolve_left hg

#print axioms two_height_pool
#print axioms general_position

end TwoHeightPool
''')
(P/'TwoHeightPool.lean').write_text(''.join(chunks))
print(len(rows),'cubes and',nodes,'tree nodes')
