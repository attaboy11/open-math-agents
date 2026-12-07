import Consequences21
import CheckerBits

/-! A bridge from the verifier's separately checked sector sums to global mass balance. -/
namespace Ordered21.Mass
open Finset Check21 Packed21

def lows (k g : ℕ) : List ℕ := (lowSeven[k-popDirect 13 g]?).getD []
def sectorMass (f : ℕ → ℕ) (k g : ℕ) : ℕ :=
  ((lows k g).map (fun l => f (128*g+l))).sum

private theorem fold_sum (l : List ℕ) (f : ℕ → ℕ) (s : ℕ) :
    l.foldl (fun a i => a+f i) s = s+(l.map f).sum := by
  induction l generalizing s with
  | nil => simp
  | cons x xs ih => simp [ih,Nat.add_assoc]

private theorem fold_pair (l : List ℕ) (f : ℕ → ℕ) (p : ℕ → Bool) (b : Bool) (s : ℕ) :
    (l.foldl (fun (a : Bool × ℕ) i => (a.1 && p i, a.2+f i)) (b,s)).2 = s+(l.map f).sum := by
  induction l generalizing b s with
  | nil => simp
  | cons x xs ih => simp [ih,Nat.add_assoc]

private theorem list_range_sum (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ,List.map_append,List.sum_append,ih,Finset.sum_range_succ]; simp

private theorem fold_range (n : ℕ) (f : ℕ → ℕ) :
    (List.range n).foldl (fun a i => a+f i) 0 = ∑ i ∈ range n, f i := by
  simp only [fold_sum, zero_add, list_range_sum]

theorem sector_mass_eq (g : ℕ) (hg : auditSector g = true) :
    sectorMass (fun s => row s%2048) 15 g = secValue secRow 24 g ∧
    sectorMass (fun t => checkedCap t-1) 14 g = secValue secDemand 300 g := by
  simp only [auditSector,Bool.and_eq_true_iff,beq_iff_eq] at hg
  constructor
  · simpa only [fold_pair,zero_add,sectorMass,lows] using hg.1.2
  · simpa only [fold_pair,zero_add,sectorMass,lows] using hg.2

private theorem of_sum_tree (d h j : ℕ) (hj : j < 2^d) (ht : sumTree d h = true) :
    totalHigh (h*2^d+j) = true := by
  induction d generalizing h j with
  | zero =>
    have hz : j=0 := by simpa using hj
    simpa [sumTree,hz] using ht
  | succ d ih =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp ht
    by_cases hl : j < 2^d
    · have E := ih (2*h) j hl ha
      rwa [pow_succ,show h*(2^d*2)+j=(2*h)*2^d+j by ring]
    · have hl' : 2^d ≤ j := by omega
      have hk : j-2^d < 2^d := by rw [pow_succ] at hj; omega
      have E := ih (2*h+1) (j-2^d) hk hb
      have he : (2*h+1)*2^d+(j-2^d)=h*2^(d+1)+j := by
        rw [show (2*h+1)*2^d = h*2^(d+1)+2^d by rw [pow_succ]; ring]; omega
      rwa [he] at E

theorem high_mass (h : ℕ) (ht : totalHigh h = true) :
    (∑ j ∈ range 8, secValue secRow 24 (8*h+j)) = cell rowMass h ∧
    (∑ j ∈ range 8, secValue secDemand 300 (8*h+j)) = cell demandMass h := by
  simpa only [totalHigh,Bool.and_eq_true_iff,beq_iff_eq,fold_range] using ht

private theorem block_sum (N W : ℕ) (f : ℕ → ℕ) :
    (∑ i ∈ range (N*W), f i) =
    ∑ h ∈ range N, ∑ j ∈ range W, f (W*h+j) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul,Finset.sum_range_add,ih,Finset.sum_range_succ,Nat.mul_comm n W]

theorem sector_balance (ha : sectorTree 13 0 = true) (ht : sumTree 10 0 = true)
    (hm : massOK = true) :
    (∑ g ∈ range 8192, sectorMass (fun t => checkedCap t-1) 14 g) =
      capDen*scale * ∑ g ∈ range 8192, sectorMass (fun s => row s%2048) 15 g := by
  have sectors (g : ℕ) (hg : g<8192) : auditSector g = true := by
    simpa only [zero_mul,zero_add] using Check21.sector_of_tree 13 0 g hg ha
  have highs (h : ℕ) (hh : h<1024) : totalHigh h = true := by
    simpa only [zero_mul,zero_add] using of_sum_tree 10 0 h hh ht
  have hs {f : ℕ → ℕ} {k b : ℕ} {tab tab' : Array (Array ℕ)}
      (h1 : ∀ g<8192, sectorMass f k g=secValue tab b g)
      (h2 : ∀ h<1024, (∑ j ∈ range 8, secValue tab b (8*h+j)) = cell tab' h) :
      (∑ g ∈ range 8192, sectorMass f k g) = ∑ h ∈ range 1024, cell tab' h := by
    calc
      _ = ∑ g ∈ range (1024*8), secValue tab b g :=
          sum_congr rfl fun g h => h1 g (mem_range.mp h)
      _ = _ := (block_sum 1024 8 _).trans (sum_congr rfl fun h hh => h2 h (mem_range.mp hh))
  rw [hs (fun g hg => (sector_mass_eq g (sectors g hg)).2) (fun h hh => (high_mass h (highs h hh)).2),
      hs (fun g hg => (sector_mass_eq g (sectors g hg)).1) (fun h hh => (high_mass h (highs h hh)).1)]
  simpa only [massOK,beq_iff_eq,fold_range] using hm

end Ordered21.Mass
