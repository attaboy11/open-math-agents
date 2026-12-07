import GapSignatures
import Mathlib.Tactic.Linarith

/-! An actual split and all adjacent remerges of its resulting fine partition
give an exact rational neighbor ratio. These recover the signature measured
by the rank-32 mass census. -/
namespace OrderedPartition.Gaps
open OrderedPartition.GapLocality

def pairScore (a b : ℕ) : ℚ :=
  if a=0 ∨ b=0 then 0 else 1/((a+b).choose a : ℚ)

def adjacent : List ℕ → ℚ
  | [] => 0
  | [_] => 0
  | a::b::bs => 1/((a+b).choose a : ℚ) + adjacent (b::bs)

theorem adjacent_path (a : ℕ) (bs : List ℕ) (hp : ∀ z∈ a::bs, 0<z) (prev : ℕ) :
    pathCost pairScore prev (a::bs) = pairScore prev a + adjacent (a::bs) := by
  induction bs generalizing a prev with
  | nil => simp [pathCost,adjacent,pairScore]
  | cons b bs ih =>
    have ha := hp a (by simp)
    have hb := hp b (by simp)
    have hbpos : ∀ z ∈ b::bs, 0<z := fun z hz => hp z (List.mem_cons_of_mem _ hz)
    rw [pathCost,adjacent,ih b hbpos a]
    simp [pairScore,ha.ne',hb.ne']

theorem path_zero_eq_adjacent (l : List ℕ) (hp : ∀ z∈l,0<z) :
    pathCost pairScore 0 l = adjacent l := by
  cases l with
  | nil => simp [pathCost,pairScore,adjacent]
  | cons z zs => simp [adjacent_path z zs hp 0,pairScore]

/-- Ordered weights of every list obtained by one adjacent merge in the
suffix, retaining the prefix verbatim. -/
def mergeWeights (s : ℚ) (pre : List ℕ) : List ℕ → List ℚ
  | [] => []
  | [_] => []
  | a::b::bs => weight s (pre ++ (a+b)::bs) :: mergeWeights s (pre++[a]) (b::bs)

theorem sum_mergeWeights (s : ℚ) (pre l : List ℕ) :
    (mergeWeights s pre l).sum = weight s (pre++l) * adjacent l := by
  induction l using List.twoStepInduction generalizing pre with
  | nil => simp [mergeWeights,adjacent]
  | singleton a => simp [mergeWeights,adjacent]
  | cons_cons a b bs _ ih =>
    rw [mergeWeights,List.sum_cons, ih,join_weight,adjacent]
    simp only [List.append_assoc,List.singleton_append,mul_add,div_eq_mul_inv,one_mul]

def rowRatio (s : ℚ) (l : List ℕ) : ℚ := weight s l / (mergeWeights s [] l).sum

private theorem denom_pos (l : List ℕ) : 0 < denominator l := by
  induction l with
  | nil => simp [denominator]
  | cons a l ih =>
    change 0 < a.factorial * denominator l
    exact Nat.mul_pos a.factorial_pos ih

theorem rowRatio_eq (s : ℚ) (hs : s≠0) (l : List ℕ) (hp : ∀ z∈l,0<z) :
    rowRatio s l = (pathCost pairScore 0 l)⁻¹ := by
  have hn : weight s l ≠ 0 := div_ne_zero hs (by exact_mod_cast (denom_pos l).ne')
  rw [rowRatio,sum_mergeWeights,List.nil_append,path_zero_eq_adjacent l hp,div_eq_mul_inv,mul_inv_rev]
  rw [mul_left_comm, mul_inv_cancel₀ hn, mul_one]

def localSplit (total : ℚ) (ctx : ℕ × ℕ × ℕ) (x : ℕ) : ℚ :=
  let (a,b,c) := ctx
  let y := b-x
  (total - pairScore a b - pairScore b c + pairScore a x +
      pairScore x y + pairScore y c)⁻¹

def contextRatios (total : ℚ) (cs : List (ℕ × ℕ × ℕ)) : List ℚ :=
  cs.flatMap (fun q => (List.range (q.2.1-1)).map fun i => localSplit total q (i+1))

/-- Every positive split of a part into an ordered pair. -/
def splitRatios (scale : ℚ) (pre : List ℕ) : List ℕ → List ℚ
  | [] => []
  | b::bs =>
    ((List.range (b-1)).map (fun i => rowRatio scale (pre ++ (i+1)::(b-(i+1))::bs))) ++
    splitRatios scale (pre++[b]) bs

theorem preceding_append (prior : ℕ) (pre : List ℕ) (a : ℕ) :
    preceding prior (pre++[a])=a := by
  induction pre generalizing prior with
  | nil => rfl
  | cons z zs ih => exact ih z

theorem splits_eq (scale : ℚ) (hs : scale≠0) (pre l : List ℕ)
    (hp : ∀ z∈pre++l, 0<z) :
    splitRatios scale pre l =
      contextRatios (pathCost pairScore 0 (pre++l)) (contexts (preceding 0 pre) l) := by
  induction l generalizing pre with
  | nil => simp [splitRatios,contextRatios,contexts]
  | cons b bs ih =>
    have htail : ∀ z∈(pre++[b])++bs,0<z := by simpa only [List.append_assoc,List.singleton_append] using hp
    rw [splitRatios,ih (pre++[b]) htail,preceding_append,List.append_assoc,List.singleton_append,contexts]
    by_cases hb : b=1
    · simp [hb]
    · simp only [hb, if_false, contextRatios,List.flatMap_cons]
      congr 1
      apply List.map_congr_left
      intro i hi
      have hi' := List.mem_range.mp hi
      have hp' : ∀ z ∈ pre++(i+1)::(b-(i+1))::bs,0<z := by
        intro z hz
        rcases List.mem_append.mp hz with hpre | hrest
        · exact hp z (List.mem_append_left _ hpre)
        · rcases List.mem_cons.mp hrest with rfl | hrest
          · omega
          · rcases List.mem_cons.mp hrest with rfl | hz
            · omega
            · exact hp z (List.mem_append_right _ (List.mem_cons_of_mem _ hz))
      rw [rowRatio_eq _ hs _ hp']
      unfold localSplit
      apply congrArg Inv.inv
      linarith [split_part pairScore 0 b (i+1) (b-(i+1)) pre bs]

#print axioms rowRatio_eq
#print axioms splits_eq
end OrderedPartition.Gaps
