import OMAReductions.R_oeis_a338024_R1

/-!
# Eight initial distances for clockwise four-peg Hanoi

A338024 uses the shortest transfer from peg zero to peg one. For each disk count
from zero through seven, an explicit path gives the upper bound. An integer
label on every position starts at zero, reaches the claimed value at the target
and increases by at most one on each legal directed edge. This proves the lower
bound. The path and label checks both run in the Lean kernel.

Source: OEIS A338024, Paul Zimmermann and Stefano Spezia; formal statement
credited to Sudharsan Rajendiran. The attaboy11 team generated the breadth-first
distance and path certificates, proved the edge and path checks, and adapted
the checks to the time-indexed paths in the registered statement.
-/

namespace A338024Initial

namespace HanoiCert
open OMA.S_oeis_a338024

/-- Exactly `k` clockwise moves between two specified configurations. -/
def Reach {n : ℕ} : ℕ → (Fin n → Fin 4) → (Fin n → Fin 4) → Prop
  | 0, s, t => s = t
  | k + 1, s, t => ∃ u, Step s u ∧ Reach k u t

end HanoiCert

/-! A finite path certificate for clockwise four-peg Hanoi.
A state is written in base four with its smallest disk in the least-significant digit.
Each pair in a certificate gives the disk moved and the resulting state's code. -/
namespace HanoiCert
open OMA.S_oeis_a338024

def decode (n s : ℕ) (d : Fin n) : Fin 4 :=
  Fin.ofNat 4 (s / 4^d.val)

def link (n s d t : ℕ) : Bool :=
  if hd : d<n then
    let k : Fin n := ⟨d,hd⟩
    decide ((∀ e : Fin n, e<k → decode n s e ≠ decode n s k ∧
        decode n s e ≠ decode n s k+1) ∧
      decode n t = Function.update (decode n s) k (decode n s k+1))
  else false

private theorem link_sound {n s d t : ℕ} (h : link n s d t = true) :
    Step (decode n s) (decode n t) := by
  unfold link at h
  split at h
  next hk =>
    refine ⟨⟨d, hk⟩, ?_⟩
    unfold Legal
    exact of_decide_eq_true h
  next => contradiction

def replay (n : ℕ) (peg : Fin 4) (s : ℕ) : List (ℕ × ℕ) → Bool
  | [] => decide (decode n s = fun _ => peg)
  | (d,t)::rest => link n s d t && replay n peg t rest

theorem replay_sound {n : ℕ} {peg : Fin 4} (s : ℕ) (path : List (ℕ × ℕ))
    (h : replay n peg s path = true) : Reach path.length (decode n s) (fun _ => peg) := by
  induction path generalizing s with
  | nil =>
    change decode n s = (fun _ => peg)
    exact of_decide_eq_true h
  | cons hd tl ih =>
    rcases hd with ⟨d,t⟩
    obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
    exact ⟨_,link_sound h₁,ih t h₂⟩

theorem zero_decode (n : ℕ) : decode n 0 = fun _ => 0 := by
  funext i
  simp [decode,Fin.ofNat]

theorem reach_lower {n : ℕ} (dist : (Fin n → Fin 4) → ℕ)
    (h : ∀ {s t}, Step s t → dist t ≤ dist s+1) {k : ℕ} {s t : Fin n → Fin 4}
    (path : Reach k s t) : dist t ≤ dist s+k := by
  induction k generalizing s with
  | zero => subst t; simp
  | succ k ih =>
    obtain ⟨v,hv,ht⟩ := path
    have := h hv
    have := ih ht
    omega

end HanoiCert

namespace HanoiCert

/-- Base-four encoding, starting with the smallest disk. -/
def enc : {n : Nat} → (Fin n → Fin 4) → Nat
  | 0, _ => 0
  | _ + 1, s => (s 0).val + 4 * enc (fun j => s j.succ)

theorem enc_lt {n : Nat} (s : Fin n → Fin 4) : enc s < 4^n := by
  induction n with
  | zero => simp [enc]
  | succ n ih =>
    have ht := ih (fun j => s j.succ)
    have h0 := (s 0).isLt
    rw [pow_succ]
    change (s 0).val + 4 * enc (fun j => s j.succ) < 4^n * 4
    omega

/-- Each pair gives the peg vacated by a move and the entire successor's code.
The smallest disk can always move. A move among the larger disks is allowed
only if the smallest disk lies on neither of the two pegs used by the move. -/
def edges : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n + 1, x =>
    let low := x % 4
    let tail := x / 4
    (low, (low + 1) % 4 + 4 * tail) ::
      ((edges n tail).filter (fun e => low != e.1 && low != (e.1 + 1) % 4)).map
        (fun e => (e.1, low + 4 * e.2))

/-- The proposed distance can rise by at most one along each outgoing edge. -/
def edgeOK (n : Nat) (dist : Nat → Nat) (x : Nat) : Bool :=
  (edges n x).all (fun e => decide (dist e.2 ≤ dist x + 1))

private theorem edges_mem {n : Nat} (s : Fin n → Fin 4) (d : Fin n)
    (h : ∀ e < d, s e ≠ s d ∧ s e ≠ s d + 1) :
    ((s d).val, enc (Function.update s d (s d + 1))) ∈ edges n (enc s) := by
  induction n with
  | zero => exact Fin.elim0 d
  | succ n ih =>
    let u : Fin n → Fin 4 := fun j => s j.succ
    have hlow : enc s % 4 = (s 0).val := by
      simp [enc, Nat.mod_eq_of_lt (s 0).isLt]
    have htail : enc s / 4 = enc u := by
      simp [enc, u, Nat.add_mul_div_left, Nat.div_eq_of_lt (s 0).isLt]
    rw [edges, hlow, htail]
    induction d using Fin.cases with
    | zero =>
      apply List.mem_cons.mpr
      left
      simp [enc, u, Fin.val_add]
    | succ d =>
      apply List.mem_cons_of_mem
      have hu : ∀ e < d, u e ≠ u d ∧ u e ≠ u d + 1 := fun e he =>
        h e.succ (Fin.succ_lt_succ_iff.mpr he)
      have ha := h 0 (Fin.succ_pos d)
      let v := Function.update u d (u d + 1)
      have hv : (fun j : Fin n => Function.update s d.succ (s d.succ + 1) j.succ) = v := by
        funext j
        by_cases hj : j = d
        · subst j; simp [v, u]
        · have hj' : j.succ ≠ d.succ := fun he => hj (Fin.succ_inj.mp he)
          simp [v, u, Function.update_of_ne hj, Function.update_of_ne hj']
      apply List.mem_map.mpr
      refine ⟨((u d).val, enc v), List.mem_filter.mpr ⟨ih u d hu, ?_⟩, ?_⟩
      · have hs : (s 0).val ≠ (u d).val := fun e => ha.1 (Fin.ext e)
        have ht : (s 0).val ≠ ((u d).val + 1) % 4 := fun e => ha.2 (Fin.ext e)
        simp [hs, ht]
      · have hd : (0 : Fin (n+1)) ≠ d.succ := Fin.ne_of_lt (Fin.succ_pos d)
        simp [enc, hv, u, Function.update_of_ne hd]

theorem step_le {n : Nat} (dist : Nat → Nat)
    (h : ∀ x < 4^n, edgeOK n dist x = true)
    {s t : Fin n → Fin 4} (hst : OMA.S_oeis_a338024.Step s t) :
    dist (enc t) ≤ dist (enc s) + 1 := by
  obtain ⟨d, hd, rfl⟩ := hst
  exact of_decide_eq_true (List.all_eq_true.mp (h (enc s) (enc_lt s)) _ (edges_mem s d hd))

end HanoiCert

namespace HanoiData

/-- Check successive arguments of a Boolean predicate. -/
def run (p : Nat → Bool) : Nat → Nat → Bool
  | _, 0 => true
  | s, m+1 => p s && run p (s+1) m

def Holds (p : Nat → Bool) (s t : Nat) := ∀ x, s ≤ x → x < t → p x = true

theorem of_run {p : Nat → Bool} {s m : Nat} (h : run p s m = true) :
    Holds p s (s+m) := by
  induction m generalizing s with
  | zero => intro x hlo hhi; omega
  | succ m ih =>
    simp only [run, Bool.and_eq_true] at h
    obtain ⟨now, later⟩ := h
    intro x hlo hhi
    by_cases e : x = s
    · exact e ▸ now
    · exact ih later x (by omega) (by omega)

theorem glue {p : Nat → Bool} {s m t : Nat}
    (left : Holds p s m) (right : Holds p m t) : Holds p s t := by
  intro x lo hi
  by_cases h : x < m
  · exact left x lo h
  · exact right x (by omega) hi

end HanoiData

/-! A distance certificate plus a legal path identifies the minimum. -/
namespace HanoiCert
open OMA.S_oeis_a338024

theorem lower_bound {n k : ℕ} {peg : Fin 4} (dist : ℕ → ℕ)
    (tested : ∀ x<4^n, edgeOK n dist x = true)
    (start : dist (enc (fun _ : Fin n => 0)) = 0)
    (finish : dist (enc (fun _ : Fin n => peg)) = k)
    (j : ℕ) (h : Reach j (fun _ : Fin n => 0) (fun _ => peg)) : k≤j := by
  have h' := reach_lower (fun s => dist (enc s)) (fun h => step_le dist tested h) h
  simpa only [start,finish,Nat.zero_add] using h'

end HanoiCert

/-! The one-peg-away OEIS statement encodes paths as finite time-indexed functions.
The following equivalence connects these time-indexed paths to successive legal moves. -/
namespace HanoiCert
open OMA.S_oeis_a338024

def Timed {n : ℕ} (k : ℕ) (s t : Fin n → Fin 4) : Prop :=
  ∃ f : Fin (k+1) → (Fin n → Fin 4),
    f 0 = s ∧ f (Fin.last k) = t ∧ ∀ i : Fin k, Step (f i.castSucc) (f i.succ)

theorem reach_iff_timed {n k : ℕ} {s t : Fin n → Fin 4} : Reach k s t ↔ Timed k s t := by
  induction k generalizing s with
  | zero =>
    constructor
    · intro eq
      exact ⟨fun _ => s,rfl,eq,Fin.elim0⟩
    · rintro ⟨f,h0,hl,_⟩
      exact h0.symm.trans hl
  | succ k ih =>
    constructor
    · rintro ⟨u,hu,ht⟩
      obtain ⟨f,f0,fl,fs⟩ := ih.mp ht
      refine ⟨Fin.cons s f,by simp,by simpa [←Fin.succ_last] using fl,?_⟩
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa [f0] using hu
      · simpa [←Fin.succ_castSucc] using fs j
    · rintro ⟨f,f0,fl,fs⟩
      refine ⟨f 1,?_,ih.mpr ⟨fun i => f i.succ,rfl,?_,?_⟩⟩
      · simpa [f0] using fs 0
      · simpa [Fin.succ_last] using fl
      · intro j
        exact fs j.succ

theorem one_iff {n k : ℕ} : OMA.S_oeis_a338024.Solvable n k ↔
    Reach k (fun _ : Fin n => 0) (fun _ => 1) := reach_iff_timed.symm

theorem exact_one {n k : ℕ} (upper : Reach k (fun _ : Fin n => 0) (fun _ => 1))
    (lower : ∀ j, Reach j (fun _ : Fin n => 0) (fun _ => 1) → k≤j) :
    OMA.S_oeis_a338024.a n = k := by
  have h : OMA.S_oeis_a338024.Solvable n k := one_iff.mpr upper
  have ne : Set.Nonempty {j : ℕ | OMA.S_oeis_a338024.Solvable n j} := ⟨k,h⟩
  exact le_antisymm (Nat.sInf_le h) (lower _ (one_iff.mp (Nat.sInf_mem ne)))

end HanoiCert

/-! Explicit shortest-path witnesses generated by clockwise BFS. Each listed pair records
the disk moved and the subsequent base-four state. Lean verifies every move. -/

namespace HanoiData
open HanoiCert OMA.S_oeis_a338024

private def path5_1 : List (ℕ × ℕ) := [
  (0,1), (0,2), (1,6), (0,7), (1,11), (2,27), (0,24), (0,25), (1,29), (0,30), (0,31), (2,47), (3,111), (0,108), (0,109), (1,97),
  (2,113), (0,114), (0,115), (3,179), (1,183), (1,187), (4,443), (0,440), (0,441), (0,442), (2,394), (2,410), (0,411), (0,408), (0,409), (1,413),
  (1,401), (3,465), (0,466), (0,467), (2,483), (1,487), (0,484), (0,485), (3,293), (2,309), (0,310), (0,311), (1,315), (3,379), (0,376), (0,377),
  (2,329), (1,333), (0,334), (2,350), (1,338), (1,342), (0,343), (0,340), (0,341)
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem verified5_1 : replay 5 1 0 path5_1 = true := by decide +kernel

theorem upper5_1 : Reach 57 (fun _ : Fin 5 => 0) (fun _ => 1) := by
  have h := replay_sound 0 path5_1 verified5_1
  rw [zero_decode] at h
  exact h

private def path6_1 : List (ℕ × ℕ) := [
  (0,1), (0,2), (1,6), (0,7), (1,11), (2,27), (0,24), (0,25), (1,29), (0,30), (0,31), (2,47), (3,111), (0,108), (0,109), (1,97),
  (2,113), (0,114), (0,115), (3,179), (1,183), (1,187), (4,443), (0,440), (0,441), (2,393), (1,397), (1,385), (3,449), (0,450), (0,451), (4,707),
  (1,711), (1,715), (2,731), (0,728), (0,729), (3,537), (1,541), (0,542), (1,530), (0,531), (0,528), (4,784), (2,800), (0,801), (2,817), (0,818),
  (1,822), (0,823), (1,827), (3,891), (0,888), (1,892), (3,956), (0,957), (0,958), (5,1982), (1,1970), (1,1974), (2,1926), (0,1927), (1,1931), (2,1947),
  (0,1944), (0,1945), (4,1177), (1,1181), (1,1169), (3,1233), (0,1234), (0,1235), (2,1251), (1,1255), (1,1259), (4,1515), (0,1512), (0,1513), (3,1321), (1,1325),
  (0,1326), (3,1390), (1,1378), (1,1382), (0,1383), (0,1380), (2,1396), (1,1400), (0,1401), (2,1353), (1,1357), (0,1358), (2,1374), (1,1362), (1,1366), (0,1367),
  (0,1364), (0,1365)
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem verified6_1 : replay 6 1 0 path6_1 = true := by decide +kernel

theorem upper6_1 : Reach 98 (fun _ : Fin 6 => 0) (fun _ => 1) := by
  have h := replay_sound 0 path6_1 verified6_1
  rw [zero_decode] at h
  exact h

private def path7_1 : List (ℕ × ℕ) := [
  (0,1), (0,2), (1,6), (0,7), (1,11), (2,27), (0,24), (0,25), (1,29), (0,30), (0,31), (2,47), (3,111), (0,108), (0,109), (1,97),
  (2,113), (0,114), (0,115), (3,179), (1,183), (1,187), (4,443), (0,440), (0,441), (2,393), (1,397), (0,398), (2,414), (1,402), (0,403), (0,400),
  (3,464), (2,480), (0,481), (2,497), (0,498), (0,499), (4,755), (1,759), (1,763), (5,1787), (0,1784), (0,1785), (0,1786), (2,1738), (2,1754), (0,1755),
  (0,1752), (0,1753), (3,1561), (1,1565), (0,1566), (1,1554), (0,1555), (0,1552), (4,1808), (2,1824), (0,1825), (2,1841), (0,1842), (0,1843), (5,2867), (1,2871),
  (1,2875), (3,2939), (0,2936), (0,2937), (0,2938), (2,2890), (2,2906), (0,2907), (0,2904), (0,2905), (4,2137), (1,2141), (0,2142), (1,2130), (0,2131), (0,2128),
  (5,3152), (2,3168), (0,3169), (2,3185), (0,3186), (0,3187), (3,3251), (1,3255), (1,3259), (4,3515), (0,3512), (0,3513), (2,3465), (1,3469), (1,3457), (3,3521),
  (0,3522), (0,3523), (4,3779), (1,3783), (1,3787), (2,3803), (0,3800), (1,3804), (2,3820), (0,3821), (0,3822), (6,7918), (1,7906), (1,7910), (3,7718), (0,7719),
  (1,7723), (3,7787), (0,7784), (0,7785), (5,4713), (1,4717), (1,4705), (2,4721), (0,4722), (1,4726), (2,4678), (0,4679), (0,4676), (4,4932), (1,4936), (0,4937),
  (1,4941), (0,4942), (0,4943), (3,5007), (2,5023), (2,5039), (5,6063), (0,6060), (0,6061), (0,6062), (1,6050), (1,6054), (0,6055), (0,6052), (0,6053), (4,5285),
  (2,5301), (2,5253), (3,5317), (0,5318), (0,5319), (1,5323), (2,5339), (0,5336), (1,5340), (2,5356), (0,5357), (0,5358), (4,5614), (1,5602), (1,5606), (0,5607),
  (0,5604), (0,5605), (3,5413), (2,5429), (0,5430), (0,5431), (1,5435), (3,5499), (0,5496), (0,5497), (2,5449), (1,5453), (0,5454), (2,5470), (1,5458), (1,5462),
  (0,5463), (0,5460), (0,5461)
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem verified7_1 : replay 7 1 0 path7_1 = true := by decide +kernel

set_option maxRecDepth 12000 in
theorem upper7_1 : Reach 179 (fun _ : Fin 7 => 0) (fun _ => 1) := by
  have h := replay_sound 0 path7_1 verified7_1
  rw [zero_decode] at h
  exact h

end HanoiData

namespace HanoiData

private def word5 (i : Nat) : Nat :=
  if i < 4 then
    if i < 2 then
      if i < 1 then
        0x161514131114131214131211131211100d0c0f0e101312110f0e11100e0d100f18171a19171619181a191c1b19181b1a1716151816151417151413161817161915141312101312110f0e11100e0d0c0f0c0b0a090f1211100e0d100f0d0c0b0e0b0a0908060908070d0c0f0e0c0b0a0d0a090807050807060403060503020100
      else
        0x282726252726252426252423252423221f2221202225242321242322202322211e1d201f1d1c1f1e201f22211f1e1d201d1c1b1a1c1b1a191b1a19181e1d1c1b171615141619181715141716141312111a1d1c1b21242322201f22211f1e1d20191c1b1a181b1a191f1e21201e1d1c1f181b1a19171a191816151817191c1b1a
    else
      if i < 3 then
        0x2f2e31302e2d302f31302f2e302f2e2d2a292c2b29282b2a2c2b2e2d2b2a2d2c35343332302f32313736393836353437343332312f2e313032313033353433362e2d2c2b2d2c2b2a2c2b2a292b2a292c2928272628272629272629282a29282b2827262523222524262524272928272a2f2e2d302e2d2c2f2d2c2b2e302f2e31
      else
        0x29282b2a28272a29272629282625242320232221232625242625282725242322232225242221242325242322242322212221201f21201f1e201f1e1d1f1e1d2018171a19171a19181a191c1b19181b1a1b1e1d1c2225242321202322201f1e211e1d201f1d1c1f1e201f22211f1e21201d1c1b1e1c1b1a1d1b1a1d1c1e1d1c1f
  else
    if i < 6 then
      if i < 5 then
        0x302f32312f3231303231343331302f322b2e2d2c2e2d302f31303332302f2e31363538373534373638373a3937363938353433363433323533323534363534372f2e2d2c2e31302f2d2c2b2e2c2f2e2d2a2d2c2b2d2c2b2e2c2b2a2d2b2e2d2c2928272a28272629272629282a29282b303332312f3231302e2d2c2f31343332
      else
        0x2a2d2c2b292c2b2a28272a292726252425282726282b2a29272a292826292827242326252326252426252827252427262322212022252423212423222023222131343332343736353336353432353433383b3a393f4241403e3d403f3d3c3b3e373a39383a393c3b3d3c3f3e3c3b3a3d363938373938373a38373639373a3938
    else
      if i < 7 then
        0x35343736343336353736353436353433302f32312f32313032313433313033323b3a3938363538373d3c3b3a3c3b3a393a39383735343736383736353736353834333231333231303231302f31302f2e2f2e2d2c2e31302f2d302f2e2c2f2e2d2e2d2c2b2d2c2b2a2c2b2a292b2a292c35343332303332312f2e2d3036353433
      else
        0x4b4a49484649484745444746444342414245444345484746444346454342414041404342403f4241434241404241403f403f3e3d3f3e3d3c3e3d3c3b3d3c3b3a36393837393c3b3a38373a39373635343d403f3e404342413f4241403e41403f3c3b3e3d3b3e3d3c3e3d403f3d3c3f3e3b3a39383a3d3c3b39383b3a383b3a39

/-- Finite-state distances from the initial tower on peg 0 for 5 disks. -/
def dist5 (x : Nat) : Nat :=
  (word5 (x / 128) >>> (8 * (x % 128))) % 256

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c5_0 : Holds (HanoiCert.edgeOK 5 dist5) 0 (0 + 128) :=
  of_run (p := (HanoiCert.edgeOK 5 dist5)) (s := 0) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c5_1 : Holds (HanoiCert.edgeOK 5 dist5) 128 (128 + 128) :=
  of_run (p := (HanoiCert.edgeOK 5 dist5)) (s := 128) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c5_2 : Holds (HanoiCert.edgeOK 5 dist5) 256 (256 + 128) :=
  of_run (p := (HanoiCert.edgeOK 5 dist5)) (s := 256) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c5_3 : Holds (HanoiCert.edgeOK 5 dist5) 384 (384 + 128) :=
  of_run (p := (HanoiCert.edgeOK 5 dist5)) (s := 384) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c5_4 : Holds (HanoiCert.edgeOK 5 dist5) 512 (512 + 128) :=
  of_run (p := (HanoiCert.edgeOK 5 dist5)) (s := 512) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c5_5 : Holds (HanoiCert.edgeOK 5 dist5) 640 (640 + 128) :=
  of_run (p := (HanoiCert.edgeOK 5 dist5)) (s := 640) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c5_6 : Holds (HanoiCert.edgeOK 5 dist5) 768 (768 + 128) :=
  of_run (p := (HanoiCert.edgeOK 5 dist5)) (s := 768) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c5_7 : Holds (HanoiCert.edgeOK 5 dist5) 896 (896 + 128) :=
  of_run (p := (HanoiCert.edgeOK 5 dist5)) (s := 896) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem check5 : ∀ x < 4^5, HanoiCert.edgeOK 5 dist5 x = true := by
  have table : Holds (HanoiCert.edgeOK 5 dist5) 0 1024 := (glue (m := 512) (glue (m := 256) (glue (m := 128) c5_0 c5_1) (glue (m := 384) c5_2 c5_3)) (glue (m := 768) (glue (m := 640) c5_4 c5_5) (glue (m := 896) c5_6 c5_7)))
  intro x hx
  exact table x (Nat.zero_le _) hx

end HanoiData

namespace HanoiData

private def word6 (i : Nat) : Nat :=
  if i < 16 then
    if i < 8 then
      if i < 4 then
        if i < 2 then
          if i < 1 then
            0x161514131114131214131211131211100d0c0f0e101312110f0e11100e0d100f18171a19171619181a191c1b19181b1a1716151816151417151413161817161915141312101312110f0e11100e0d0c0f0c0b0a090f1211100e0d100f0d0c0b0e0b0a0908060908070d0c0f0e0c0b0a0d0a090807050807060403060503020100
          else
            0x282726252726252426252423252423221f2221202225242321242322202322211e1d201f1d1c1f1e201f22211f1e1d201d1c1b1a1c1b1a191b1a19181e1d1c1b171615141619181715141716141312111a1d1c1b21242322201f22211f1e1d20191c1b1a181b1a191f1e21201e1d1c1f181b1a19171a191816151817191c1b1a
        else
          if i < 3 then
            0x2f2e31302e2d302f31302f2e302f2e2d2a292c2b29282b2a2c2b2e2d2b2a2d2c35343332302f32313736393836353437343332312f2e313032313033353433362e2d2c2b2d2c2b2a2c2b2a292b2a292c2928272628272629272629282a29282b2827262523222524262524272928272a2f2e2d302e2d2c2f2d2c2b2e302f2e31
          else
            0x29282b2a28272a29272629282625242320232221232625242625282725242322232225242221242325242322242322212221201f21201f1e201f1e1d1f1e1d2018171a19171a19181a191c1b19181b1a1b1e1d1c2225242321202322201f1e211e1d201f1d1c1f1e201f22211f1e21201d1c1b1e1c1b1a1d1b1a1d1c1e1d1c1f
      else
        if i < 6 then
          if i < 5 then
            0x302f32312f3231303231343331302f322b2e2d2c2e2d302f31303332302f2e31363538373534373638373a3937363938353433363433323533323534363534372f2e2d2c2e31302f2d2c2b2e2c2f2e2d2a2d2c2b2d2c2b2e2c2b2a2d2b2e2d2c2928272a28272629272629282a29282b303332312f3231302e2d2c2f31343332
          else
            0x2a2d2c2b292c2b2a28272a292726252425282726282b2a29272a292826292827242326252326252426252827252427262322212022252423212423222023222131343332343736353336353432353433383b3a393f4241403e3d403f3d3c3b3e373a39383a393c3b3d3c3f3e3c3b3a3d363938373938373a38373639373a3938
        else
          if i < 7 then
            0x35343736343336353736353436353433302f32312f32313032313433313033323b3a3938363538373d3c3b3a3c3b3a393a39383735343736383736353736353834333231333231303231302f31302f2e2f2e2d2c2e31302f2d302f2e2c2f2e2d2e2d2c2b2d2c2b2a2c2b2a292b2a292c35343332303332312f2e2d3036353433
          else
            0x4b4a49484649484745444746444342414245444345484746444346454342414041404342403f4241434241404241403f403f3e3d3f3e3d3c3e3d3c3b3d3c3b3a36393837393c3b3a38373a39373635343d403f3e404342413f4241403e41403f3c3b3e3d3b3e3d3c3e3d403f3d3c3f3e3b3a39383a3d3c3b39383b3a383b3a39
    else
      if i < 12 then
        if i < 10 then
          if i < 9 then
            0x474645444645444345444342444342454241404341403f42403f42414342414441403f42403f3e413f3e4140424140434847464947464548464544474948474a5655545351545352504f4e51535251504d504f4e504f4e514f4e4d504e51504f4c4b4a4d4b4a494c4a49484b4d4c4b4e575655545255545351504f5258575659
          else
            0x51504f4e504f4e4d4f4e4d4c4e4d4c4b4c4b4a494b4e4d4c4a4d4c4b494c4b4a4b4a49484a49484749484746484746495251504f4d504f4e4c4b4a4d4f4e4d4c48474645474a494846494847454847464746454446454447454447464847464946454443414043424443464547464548494c4b4a4c4b4a4d4b4a494c4a4d4c4b
        else
          if i < 11 then
            0x58575a59575659585a59585759585756535255545251545355545756545356555e5d5c5b59585b5a605f62615f5e5d605d5c5b5a58575a595b5a595c5e5d5c5f575655545655545355545352545352555251505351504f52504f5251535251545958575654535655575655585a59585b5857565957565558565554575958575a
          else
            0x525154535150535254535251535251504d4c4f4e4c4f4e4d4f4e51504e4d504f54535655535255545655545355545352535251505251504f51504f4e504f4e5149484b4a484b4a494b4a4d4c4a494c4b48474a49474649484a494c4b49484b4a4f4e51504e4d504f51505352504f52514e4d4c4f4d4c4b4e4c4b4e4d4f4e4d50
      else
        if i < 14 then
          if i < 13 then
            0x35343736343336353736353436353433302f32312f2e313032313433313033323b3a3938363538373d3c3f3e3c3b3a3d3a39383735343736383736393b3a393c34333231333231303231302f31302f322f2e2d302e2d2c2f2d2c2f2e302f2e313635343331303332343336353736353835343336343332353332313436353437
          else
            0x2b2e2d2c2a2d2c2b2d2c2f2e2c2b2a2d26292827292c2b2a2c2b2e2d2b2a292c31303332302f32313332353432313433302f2e312f2e2d302e2d302f31302f32323534333538373638373a3937363534393c3b3a404342413f3e41403e3d3c3f3c3b3e3d3b3a3d3c3e3d403f3d3c3f3e3b3a39383a39383b39383b3a3c3b3a3d
        else
          if i < 15 then
            0x424144434140434244434241434241403d3c3f3e3c3f3e3d3f3e41403e3d403f403f3e3d3b3e3d3c3e3d403f3d3c3b3e3f3e3d3c3a3d3c3b3938373a3c3b3a3d41403f3e403f3e3d3f3e3d3c3e3d3c3b3c3b3a393b3e3d3c3a3d3c3b393c3b3a3b3a39383639383739383736383736393a393837353837363433323537363538
          else
            0x4c4b4a49474a49484a494c4b49484746434645444649484749484b4a48474645464548474544474648474645474645444544434244434241434241404241403f373a39383a3d3c3b3d3c3f3e3c3b3a3d3e41403f41444342444346454342414441404342403f42414342454442414443403f3e3d3f3e3d403e3d403f3d403f3e
  else
    if i < 24 then
      if i < 20 then
        if i < 18 then
          if i < 17 then
            0x4c4b4a494b4a49484a4948474948474a474645484645444745444746484746494e4d4c4b49484b4a4c4b4e4d4f4e4d504d4c4b4e4c4b4a4d4b4a494c4e4d4c4f575655545659585755545756545352515a5d5c5b5d5c5b5e5c5b5a5d5b5e5d5c5958575a58575659575655585a59585b58575655575a5958565558575958575a
          else
            0x5251504f51545352504f52514f4e4d4c55585756585b5a59575a59585659585754535655535655545655545355545356535251505255545351504f52504f4e4d4d4c4b4a4c4f4e4d4b4e4d4c4a4d4c4b505352515356555452515453555453564f5251504e4d504f51505352545352554e51504f51504f52504f4e514f525150
        else
          if i < 19 then
            0x65646766646366656766656466656463605f62615f5e616062616463616063626b6a6968666568676d6c6f6e6c6b6a6d6a69686765646766686766696b6a696c64636261636261606261605f61605f625f5e5d5c5e5d5c5f5d5c5f5e605f5e615e5d5c5b59585b5a5c5b5a5d5f5e5d6065646366646362656362616466656467
          else
            0x5352555452555453555457565453565556595857595c5b5a5c5b5e5d5b5a595859585b5a58575a595b5a59585a595857585756555756555456555453555453564e4d504f4d504f4e504f52514f4e5150515453525457565557565958565554575453565553525554565558575554575653525154525150535150535254535255
      else
        if i < 22 then
          if i < 21 then
            0x666568676568676668676a6967666568616463626463666567666968666564676c6b6e6d6b6a6d6c6e6d706f6d6c6f6e6b6a696c6a69686b69686b6a6c6b6a6d65646362646766656362616462656463606362616362616462616063616463625f5e5d605e5d5c5f5d5c5f5e605f5e61666968676568676664636265676a6968
          else
            0x54575655575a595856595857555857565b5e5d5c5e61605f5d605f5e5c5f5e5d5a595c5b595c5b5a5c5b5e5d5b5a5d5c59585756585b5a59575a595856595857676a69686a6d6c6b696c6b6a686b6a696e71706f7578777674737675737271746d706f6e706f727173727574727170736c6f6e6d6f6e6d706e6d6c6f6d706f6e
        else
          if i < 23 then
            0x434245444245444345444746444342453e41403f41444342444346454342414449484b4a48474a494b4a4d4c4a494c4b4847464947464548464548474948474a4241403f41444342403f42413f3e3d3c3d403f3e404342413f4241403e41403f3c3b3e3d3b3e3d3c3e3d403f3d3c3f3e3b3a39383a3d3c3b393c3b3a383b3a39
          else
            0x4d4c4b4a4c4f4e4d4b4a4d4c4a494847484b4a494b4e4d4c4a4d4c4b494c4b4a474649484649484749484b4a48474a494645444345484746444346454342414044474645474a494846494847454847464b4e4d4c5255545351505352504f4e514a4d4c4b4d4c4f4e504f52514f4e4d50494c4b4a4c4b4a4d4b4a494c4a4d4c4b
    else
      if i < 28 then
        if i < 26 then
          if i < 25 then
            0x5958575658575655575655545655545354535251535655545255545351545352535251504e51504f51504f4e504f4e515251504f4d504f4e4c4b4a4d4f4e4d5064636261636261606261605f61605f5e5f5e5d5c5e61605f5d5c5f5e5c5f5e5d5e5d5c5b59585b5a585756595b5a595c5d5c5b5a5c5b5a595b5a59585a59585b
          else
            0x636261605e61605f5d5c5f5e5c5b5a595a5d5c5b5d605f5e5c5b5e5d5b5a595859585b5a58575a595b5a59585a595857585756555756555456555453555453525a595857595c5b5a58575a595756555455585756585b5a59575a5958565958575453565553565554565558575554575653525150525554535154535250535251
        else
          if i < 27 then
            0x6a696c6b69686b6a6c6b6a696b6a696865646766646366656766696866656867706f6e6d6b6a6d6c6e6d706f6d6c6b6e6f6e6d6c6a696c6b6968676a6c6b6a6d6968676668676665676665646665646364636261636261646261646361646362636261605e61605f5d5c5b5e605f5e616a696867656867666463626567666568
          else
            0x646362615f6261606261646361605f625b5e5d5c5e61605f61606362605f5e6166656867656467666867666567666564656463626463626163626160626160635b5a5d5c5a5d5c5b5d5c5f5e5c5b5a5d56595857595c5b5a5c5b5e5d5b5a595c61606362605f62616362656462616463605f5e615f5e5d605e5d605f61605f62
      else
        if i < 30 then
          if i < 29 then
            0x6b6a6d6c6a6d6c6b6d6c6f6e6c6b6e6d6e71706f71707372747376757372717471707372706f72717372757472717473706f6e716f6e6d706e6d706f71706f726a696867696c6b6a68676a69676665646d706f6e706f6e716f6e6d706e71706f6c6b6a6d6b6a696c6a696c6b6d6c6b6e6b6a69686a6d6c6b69686b6a686b6a69
          else
            0x65646362646766656366656462656463686b6a696b6e6d6c6a6d6c6b696c6b6a676669686669686769686b6a68676a69666564636568676664676665636665646c6f6e6d6f7271706e71706f6d706f6e737675747a7d7c7b79787b7a78777679727574737574777678777a797776757871747372747372757372717472757473
        else
          if i < 31 then
            0x78777a79777679787a79787779787776737275747275747375747776747376757675787775747776787776757776757475747372747372717372717072717073777675747675747375747372747372717271706f71747372707372716f72717071706f6e706f6e6d6f6e6d6c6e6d6c6f706f6e6d6f6e6d6c6e6d6c6b6d6c6b6a
          else
            0x8685848381848382807f82817f7e7d7c7d807f7e808382817f7e81807e7d7c7b7c7b7e7d7b7a7d7c7e7d7c7b7d7c7b7a7b7a79787a7978777978777678777675797c7b7a7c7f7e7d7b7a7d7c7a797877787b7a797b7e7d7c7a7d7c7b797c7b7a777679787679787779787b7a78777a7976757473757877767477767573767574

/-- Finite-state distances from the initial tower on peg 0 for 6 disks. -/
def dist6 (x : Nat) : Nat :=
  (word6 (x / 128) >>> (8 * (x % 128))) % 256

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c6_0 : Holds (HanoiCert.edgeOK 6 dist6) 0 (0 + 128) :=
  of_run (p := (HanoiCert.edgeOK 6 dist6)) (s := 0) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c6_1 : Holds (HanoiCert.edgeOK 6 dist6) 128 (128 + 128) :=
  of_run (p := (HanoiCert.edgeOK 6 dist6)) (s := 128) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c6_2 : Holds (HanoiCert.edgeOK 6 dist6) 256 (256 + 128) :=
  of_run (p := (HanoiCert.edgeOK 6 dist6)) (s := 256) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c6_3 : Holds (HanoiCert.edgeOK 6 dist6) 384 (384 + 128) :=
  of_run (p := (HanoiCert.edgeOK 6 dist6)) (s := 384) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c6_4 : Holds (HanoiCert.edgeOK 6 dist6) 512 (512 + 128) :=
  of_run (p := (HanoiCert.edgeOK 6 dist6)) (s := 512) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c6_5 : Holds (HanoiCert.edgeOK 6 dist6) 640 (640 + 128) :=
  of_run (p := (HanoiCert.edgeOK 6 dist6)) (s := 640) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c6_6 : Holds (HanoiCert.edgeOK 6 dist6) 768 (768 + 128) :=
  of_run (p := (HanoiCert.edgeOK 6 dist6)) (s := 768) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c6_7 : Holds (HanoiCert.edgeOK 6 dist6) 896 (896 + 128) :=
  of_run (p := (HanoiCert.edgeOK 6 dist6)) (s := 896) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c6_8 : Holds (HanoiCert.edgeOK 6 dist6) 1024 (1024 + 128) :=
  of_run (p := (HanoiCert.edgeOK 6 dist6)) (s := 1024) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c6_9 : Holds (HanoiCert.edgeOK 6 dist6) 1152 (1152 + 128) :=
  of_run (p := (HanoiCert.edgeOK 6 dist6)) (s := 1152) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c6_10 : Holds (HanoiCert.edgeOK 6 dist6) 1280 (1280 + 128) :=
  of_run (p := (HanoiCert.edgeOK 6 dist6)) (s := 1280) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c6_11 : Holds (HanoiCert.edgeOK 6 dist6) 1408 (1408 + 128) :=
  of_run (p := (HanoiCert.edgeOK 6 dist6)) (s := 1408) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c6_12 : Holds (HanoiCert.edgeOK 6 dist6) 1536 (1536 + 128) :=
  of_run (p := (HanoiCert.edgeOK 6 dist6)) (s := 1536) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c6_13 : Holds (HanoiCert.edgeOK 6 dist6) 1664 (1664 + 128) :=
  of_run (p := (HanoiCert.edgeOK 6 dist6)) (s := 1664) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c6_14 : Holds (HanoiCert.edgeOK 6 dist6) 1792 (1792 + 128) :=
  of_run (p := (HanoiCert.edgeOK 6 dist6)) (s := 1792) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c6_15 : Holds (HanoiCert.edgeOK 6 dist6) 1920 (1920 + 128) :=
  of_run (p := (HanoiCert.edgeOK 6 dist6)) (s := 1920) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c6_16 : Holds (HanoiCert.edgeOK 6 dist6) 2048 (2048 + 128) :=
  of_run (p := (HanoiCert.edgeOK 6 dist6)) (s := 2048) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c6_17 : Holds (HanoiCert.edgeOK 6 dist6) 2176 (2176 + 128) :=
  of_run (p := (HanoiCert.edgeOK 6 dist6)) (s := 2176) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c6_18 : Holds (HanoiCert.edgeOK 6 dist6) 2304 (2304 + 128) :=
  of_run (p := (HanoiCert.edgeOK 6 dist6)) (s := 2304) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c6_19 : Holds (HanoiCert.edgeOK 6 dist6) 2432 (2432 + 128) :=
  of_run (p := (HanoiCert.edgeOK 6 dist6)) (s := 2432) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c6_20 : Holds (HanoiCert.edgeOK 6 dist6) 2560 (2560 + 128) :=
  of_run (p := (HanoiCert.edgeOK 6 dist6)) (s := 2560) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c6_21 : Holds (HanoiCert.edgeOK 6 dist6) 2688 (2688 + 128) :=
  of_run (p := (HanoiCert.edgeOK 6 dist6)) (s := 2688) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c6_22 : Holds (HanoiCert.edgeOK 6 dist6) 2816 (2816 + 128) :=
  of_run (p := (HanoiCert.edgeOK 6 dist6)) (s := 2816) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c6_23 : Holds (HanoiCert.edgeOK 6 dist6) 2944 (2944 + 128) :=
  of_run (p := (HanoiCert.edgeOK 6 dist6)) (s := 2944) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c6_24 : Holds (HanoiCert.edgeOK 6 dist6) 3072 (3072 + 128) :=
  of_run (p := (HanoiCert.edgeOK 6 dist6)) (s := 3072) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c6_25 : Holds (HanoiCert.edgeOK 6 dist6) 3200 (3200 + 128) :=
  of_run (p := (HanoiCert.edgeOK 6 dist6)) (s := 3200) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c6_26 : Holds (HanoiCert.edgeOK 6 dist6) 3328 (3328 + 128) :=
  of_run (p := (HanoiCert.edgeOK 6 dist6)) (s := 3328) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c6_27 : Holds (HanoiCert.edgeOK 6 dist6) 3456 (3456 + 128) :=
  of_run (p := (HanoiCert.edgeOK 6 dist6)) (s := 3456) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c6_28 : Holds (HanoiCert.edgeOK 6 dist6) 3584 (3584 + 128) :=
  of_run (p := (HanoiCert.edgeOK 6 dist6)) (s := 3584) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c6_29 : Holds (HanoiCert.edgeOK 6 dist6) 3712 (3712 + 128) :=
  of_run (p := (HanoiCert.edgeOK 6 dist6)) (s := 3712) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c6_30 : Holds (HanoiCert.edgeOK 6 dist6) 3840 (3840 + 128) :=
  of_run (p := (HanoiCert.edgeOK 6 dist6)) (s := 3840) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c6_31 : Holds (HanoiCert.edgeOK 6 dist6) 3968 (3968 + 128) :=
  of_run (p := (HanoiCert.edgeOK 6 dist6)) (s := 3968) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem check6 : ∀ x < 4^6, HanoiCert.edgeOK 6 dist6 x = true := by
  have table : Holds (HanoiCert.edgeOK 6 dist6) 0 4096 := (glue (m := 2048) (glue (m := 1024) (glue (m := 512) (glue (m := 256) (glue (m := 128) c6_0 c6_1) (glue (m := 384) c6_2 c6_3)) (glue (m := 768) (glue (m := 640) c6_4 c6_5) (glue (m := 896) c6_6 c6_7))) (glue (m := 1536) (glue (m := 1280) (glue (m := 1152) c6_8 c6_9) (glue (m := 1408) c6_10 c6_11)) (glue (m := 1792) (glue (m := 1664) c6_12 c6_13) (glue (m := 1920) c6_14 c6_15)))) (glue (m := 3072) (glue (m := 2560) (glue (m := 2304) (glue (m := 2176) c6_16 c6_17) (glue (m := 2432) c6_18 c6_19)) (glue (m := 2816) (glue (m := 2688) c6_20 c6_21) (glue (m := 2944) c6_22 c6_23))) (glue (m := 3584) (glue (m := 3328) (glue (m := 3200) c6_24 c6_25) (glue (m := 3456) c6_26 c6_27)) (glue (m := 3840) (glue (m := 3712) c6_28 c6_29) (glue (m := 3968) c6_30 c6_31)))))
  intro x hx
  exact table x (Nat.zero_le _) hx

end HanoiData

namespace HanoiData

private def word7 (i : Nat) : Nat :=
  if i < 64 then
    if i < 32 then
      if i < 16 then
        if i < 8 then
          if i < 4 then
            if i < 2 then
              if i < 1 then
                0x161514131114131214131211131211100d0c0f0e101312110f0e11100e0d100f18171a19171619181a191c1b19181b1a1716151816151417151413161817161915141312101312110f0e11100e0d0c0f0c0b0a090f1211100e0d100f0d0c0b0e0b0a0908060908070d0c0f0e0c0b0a0d0a090807050807060403060503020100
              else
                0x282726252726252426252423252423221f2221202225242321242322202322211e1d201f1d1c1f1e201f22211f1e1d201d1c1b1a1c1b1a191b1a19181e1d1c1b171615141619181715141716141312111a1d1c1b21242322201f22211f1e1d20191c1b1a181b1a191f1e21201e1d1c1f181b1a19171a191816151817191c1b1a
            else
              if i < 3 then
                0x2f2e31302e2d302f31302f2e302f2e2d2a292c2b29282b2a2c2b2e2d2b2a2d2c35343332302f32313736393836353437343332312f2e313032313033353433362e2d2c2b2d2c2b2a2c2b2a292b2a292c2928272628272629272629282a29282b2827262523222524262524272928272a2f2e2d302e2d2c2f2d2c2b2e302f2e31
              else
                0x29282b2a28272a29272629282625242320232221232625242625282725242322232225242221242325242322242322212221201f21201f1e201f1e1d1f1e1d2018171a19171a19181a191c1b19181b1a1b1e1d1c2225242321202322201f1e211e1d201f1d1c1f1e201f22211f1e21201d1c1b1e1c1b1a1d1b1a1d1c1e1d1c1f
          else
            if i < 6 then
              if i < 5 then
                0x302f32312f3231303231343331302f322b2e2d2c2e2d302f31303332302f2e31363538373534373638373a3937363938353433363433323533323534363534372f2e2d2c2e31302f2d2c2b2e2c2f2e2d2a2d2c2b2d2c2b2e2c2b2a2d2b2e2d2c2928272a28272629272629282a29282b303332312f3231302e2d2c2f31343332
              else
                0x2a2d2c2b292c2b2a28272a292726252425282726282b2a29272a292826292827242326252326252426252827252427262322212022252423212423222023222131343332343736353336353432353433383b3a393f4241403e3d403f3d3c3b3e373a39383a393c3b3d3c3f3e3c3b3a3d363938373938373a38373639373a3938
            else
              if i < 7 then
                0x35343736343336353736353436353433302f32312f32313032313433313033323b3a3938363538373d3c3b3a3c3b3a393a39383735343736383736353736353834333231333231303231302f31302f2e2f2e2d2c2e31302f2d302f2e2c2f2e2d2e2d2c2b2d2c2b2a2c2b2a292b2a292c35343332303332312f2e2d3036353433
              else
                0x4b4a49484649484745444746444342414245444345484746444346454342414041404342403f4241434241404241403f403f3e3d3f3e3d3c3e3d3c3b3d3c3b3a36393837393c3b3a38373a39373635343d403f3e404342413f4241403e41403f3c3b3e3d3b3e3d3c3e3d403f3d3c3f3e3b3a39383a3d3c3b39383b3a383b3a39
        else
          if i < 12 then
            if i < 10 then
              if i < 9 then
                0x474645444645444345444342444342454241404341403f42403f42414342414441403f42403f3e413f3e4140424140434847464947464548464544474948474a5655545351545352504f4e51535251504d504f4e504f4e514f4e4d504e51504f4c4b4a4d4b4a494c4a49484b4d4c4b4e575655545255545351504f5258575659
              else
                0x51504f4e504f4e4d4f4e4d4c4e4d4c4b4c4b4a494b4e4d4c4a4d4c4b494c4b4a4b4a49484a49484749484746484746495251504f4d504f4e4c4b4a4d4f4e4d4c48474645474a494846494847454847464746454446454447454447464847464946454443414043424443464547464548494c4b4a4c4b4a4d4b4a494c4a4d4c4b
            else
              if i < 11 then
                0x58575a59575659585a59585759585756535255545251545355545756545356555e5d5c5b59585b5a605f62615f5e5d605d5c5b5a58575a595b5a595c5e5d5c5f575655545655545355545352545352555251505351504f52504f5251535251545958575654535655575655585a59585b5857565957565558565554575958575a
              else
                0x525154535150535254535251535251504d4c4f4e4c4f4e4d4f4e51504e4d504f54535655535255545655545355545352535251505251504f51504f4e504f4e5149484b4a484b4a494b4a4d4c4a494c4b48474a49474649484a494c4b49484b4a4f4e51504e4d504f51505352504f52514e4d4c4f4d4c4b4e4c4b4e4d4f4e4d50
          else
            if i < 14 then
              if i < 13 then
                0x35343736343336353736353436353433302f32312f2e313032313433313033323b3a3938363538373d3c3f3e3c3b3a3d3a39383735343736383736393b3a393c34333231333231303231302f31302f322f2e2d302e2d2c2f2d2c2f2e302f2e313635343331303332343336353736353835343336343332353332313436353437
              else
                0x2b2e2d2c2a2d2c2b2d2c2f2e2c2b2a2d26292827292c2b2a2c2b2e2d2b2a292c31303332302f32313332353432313433302f2e312f2e2d302e2d302f31302f32323534333538373638373a3937363534393c3b3a404342413f3e41403e3d3c3f3c3b3e3d3b3a3d3c3e3d403f3d3c3f3e3b3a39383a39383b39383b3a3c3b3a3d
            else
              if i < 15 then
                0x424144434140434244434241434241403d3c3f3e3c3f3e3d3f3e41403e3d403f403f3e3d3b3e3d3c3e3d403f3d3c3b3e3f3e3d3c3a3d3c3b3938373a3c3b3a3d41403f3e403f3e3d3f3e3d3c3e3d3c3b3c3b3a393b3e3d3c3a3d3c3b393c3b3a3b3a39383639383739383736383736393a393837353837363433323537363538
              else
                0x4c4b4a49474a49484a494c4b49484746434645444649484749484b4a48474645464548474544474648474645474645444544434244434241434241404241403f373a39383a3d3c3b3d3c3f3e3c3b3a3d3e41403f41444342444346454342414441404342403f42414342454442414443403f3e3d3f3e3d403e3d403f3d403f3e
      else
        if i < 24 then
          if i < 20 then
            if i < 18 then
              if i < 17 then
                0x4c4b4a494b4a49484a4948474948474a474645484645444745444746484746494e4d4c4b49484b4a4c4b4e4d4f4e4d504d4c4b4e4c4b4a4d4b4a494c4e4d4c4f575655545659585755545756545352515a5d5c5b5d5c5b5e5c5b5a5d5b5e5d5c5958575a58575659575655585a59585b58575655575a5958565558575958575a
              else
                0x5251504f51545352504f52514f4e4d4c55585756585b5a59575a59585659585754535655535655545655545355545356535251505255545351504f52504f4e4d4d4c4b4a4c4f4e4d4b4e4d4c4a4d4c4b505352515356555452515453555453564f5251504e4d504f51505352545352554e51504f51504f52504f4e514f525150
            else
              if i < 19 then
                0x65646766646366656766656466656463605f62615f5e616062616463616063626b6a6968666568676d6c6f6e6c6b6a6d6a69686765646766686766696b6a696c64636261636261606261605f61605f625f5e5d5c5e5d5c5f5d5c5f5e605f5e615e5d5c5b59585b5a5c5b5a5d5f5e5d6065646366646362656362616466656467
              else
                0x5352555452555453555457565453565556595857595c5b5a5c5b5e5d5b5a595859585b5a58575a595b5a59585a595857585756555756555456555453555453564e4d504f4d504f4e504f52514f4e5150515453525457565557565958565554575453565553525554565558575554575653525154525150535150535254535255
          else
            if i < 22 then
              if i < 21 then
                0x666568676568676668676a6967666568616463626463666567666968666564676c6b6e6d6b6a6d6c6e6d706f6d6c6f6e6b6a696c6a69686b69686b6a6c6b6a6d65646362646766656362616462656463606362616362616462616063616463625f5e5d605e5d5c5f5d5c5f5e605f5e61666968676568676664636265676a6968
              else
                0x54575655575a595856595857555857565b5e5d5c5e61605f5d605f5e5c5f5e5d5a595c5b595c5b5a5c5b5e5d5b5a5d5c59585756585b5a59575a595856595857676a69686a6d6c6b696c6b6a686b6a696e71706f7578777674737675737271746d706f6e706f727173727574727170736c6f6e6d6f6e6d706e6d6c6f6d706f6e
            else
              if i < 23 then
                0x434245444245444345444746444342453e41403f41444342444346454342414449484b4a48474a494b4a4d4c4a494c4b4847464947464548464548474948474a4241403f41444342403f42413f3e3d3c3d403f3e404342413f4241403e41403f3c3b3e3d3b3e3d3c3e3d403f3d3c3f3e3b3a39383a3d3c3b393c3b3a383b3a39
              else
                0x4d4c4b4a4c4f4e4d4b4a4d4c4a494847484b4a494b4e4d4c4a4d4c4b494c4b4a474649484649484749484b4a48474a494645444345484746444346454342414044474645474a494846494847454847464b4e4d4c5255545351505352504f4e514a4d4c4b4d4c4f4e504f52514f4e4d50494c4b4a4c4b4a4d4b4a494c4a4d4c4b
        else
          if i < 28 then
            if i < 26 then
              if i < 25 then
                0x5958575658575655575655545655545354535251535655545255545351545352535251504e51504f51504f4e504f4e515251504f4d504f4e4c4b4a4d4f4e4d5064636261636261606261605f61605f5e5f5e5d5c5e61605f5d5c5f5e5c5f5e5d5e5d5c5b59585b5a585756595b5a595c5d5c5b5a5c5b5a595b5a59585a59585b
              else
                0x636261605e61605f5d5c5f5e5c5b5a595a5d5c5b5d605f5e5c5b5e5d5b5a595859585b5a58575a595b5a59585a595857585756555756555456555453555453525a595857595c5b5a58575a595756555455585756585b5a59575a5958565958575453565553565554565558575554575653525150525554535154535250535251
            else
              if i < 27 then
                0x6a696c6b69686b6a6c6b6a696b6a696865646766646366656766696866656867706f6e6d6b6a6d6c6e6d706f6d6c6b6e6f6e6d6c6a696c6b6968676a6c6b6a6d6968676668676665676665646665646364636261636261646261646361646362636261605e61605f5d5c5b5e605f5e616a696867656867666463626567666568
              else
                0x646362615f6261606261646361605f625b5e5d5c5e61605f61606362605f5e6166656867656467666867666567666564656463626463626163626160626160635b5a5d5c5a5d5c5b5d5c5f5e5c5b5a5d56595857595c5b5a5c5b5e5d5b5a595c61606362605f62616362656462616463605f5e615f5e5d605e5d605f61605f62
          else
            if i < 30 then
              if i < 29 then
                0x6b6a6d6c6a6d6c6b6d6c6f6e6c6b6e6d6e71706f71707372747376757372717471707372706f72717372757472717473706f6e716f6e6d706e6d706f71706f726a696867696c6b6a68676a69676665646d706f6e706f6e716f6e6d706e71706f6c6b6a6d6b6a696c6a696c6b6d6c6b6e6b6a69686a6d6c6b69686b6a686b6a69
              else
                0x65646362646766656366656462656463686b6a696b6e6d6c6a6d6c6b696c6b6a676669686669686769686b6a68676a69666564636568676664676665636665646c6f6e6d6f7271706e71706f6d706f6e737675747a7d7c7b79787b7a78777679727574737574777678777a797776757871747372747372757372717472757473
            else
              if i < 31 then
                0x78777a79777679787a79787779787776737275747275747375747776747376757675787775747776787776757776757475747372747372717372717072717073777675747675747375747372747372717271706f71747372707372716f72717071706f6e706f6e6d6f6e6d6c6e6d6c6f706f6e6d6f6e6d6c6e6d6c6b6d6c6b6a
              else
                0x8685848381848382807f82817f7e7d7c7d807f7e808382817f7e81807e7d7c7b7c7b7e7d7b7a7d7c7e7d7c7b7d7c7b7a7b7a79787a7978777978777678777675797c7b7a7c7f7e7d7b7a7d7c7a797877787b7a797b7e7d7c7a7d7c7b797c7b7a777679787679787779787b7a78777a7976757473757877767477767573767574
    else
      if i < 48 then
        if i < 40 then
          if i < 36 then
            if i < 34 then
              if i < 33 then
                0x8f8e8d8c8a8d8c8b8988878a8c8b8a89868988878988878a88878689878a898885848386848382858382818486858487908f8e8d8b8e8d8c8a89888b91908f929a99989795989796949392959796959491949392949392959392919492959493908f8e918f8e8d908e8d8c8f91908f929b9a999896999897959493969c9b9a9d
              else
                0x9594939294939291939291909291908f908f8e8d8f9291908e91908f8d908f8e8f8e8d8c8e8d8c8b8d8c8b8a8c8b8a8d9695949391949392908f8e9193929194908f8e8d8f9291908e8d8c8f8d8c8b8a8b8e8d8c8e8d8c8f8d8c8b8e8c8f8e8d8a89888b8988878a88878a898b8a898c91908f8e909392918f8e8d9092919093
            else
              if i < 35 then
                0x78777675777675747675747375747376737271747271707371707372747372757271707371706f72706f7271737271747978777a78777679777675787a79787b878685848285848381807f82848382817e81807f81807f82807f7e817f8281807d7c7b7e7c7b7a7d7b7a797c7e7d7c7f8887868583868584828180838988878a
              else
                0x8281807f81807f7e807f7e7d7f7e7d7c7d7c7b7a7c7f7e7d7b7e7d7c7a7d7c7b7c7b7a79777a79787a7978777978777a7b7a797876797877757473767877767975747372747372717372717072717073706f6e716f6e6d706e6d706f71706f727776757472717473757477767877767976757477757473767473727577767578
          else
            if i < 38 then
              if i < 37 then
                0x7d7c7b7a7c7b7a797b7a79787a79787b7877767573727574767578777978777a7f7e7d7c7a797c7b7d7c7f7e807f7e817e7d7c7f7d7c7b7e7c7b7a7d7f7e7d8088878685878a89888685848785848382838685848685848785848386848786858281808381807f82807f7e818382818489888786888b8a89878685888a89888b
              else
                0x838281808285848381808382807f7e7d7e81807f81848382808382817f8281807d7c7f7e7c7f7e7d7f7e7d7c7e7d7c7f7c7b7a797b7e7d7c7a7d7c7b797c7b7a7e7d7c7b7d807f7e7c7f7e7d7b7e7d7c7d7c7b7a7c7f7e7d7b7a7d7c7e7d7c7f7c7b7a79777679787a797c7b7d7c7b7e7f8281808281808381807f8280838281
            else
              if i < 39 then
                0x8a89888789888786888786858786858485848382848786858386858482858483848382817f8281808281807f81807f82838281807e81807f7d7c7b7e807f7e818d8c8b8a8c8b8a898b8a89888a89888788878685878a89888689888785888786878685848285848381807f82848382858e8d8c8b898c8b8a888786898b8a898c
              else
                0x949392918f9291908e8d908f8d8c8b8a8b8e8d8c8e91908f8d8c8f8e8c8b8a898a898c8b89888b8a8c8b8a898b8a8988898887868887868587868584868584838b8a89888a8d8c8b89888b8a8887868586898887898c8b8a888b8a89878a89888584878684878685878689888685888784838281838685848285848381848382
        else
          if i < 44 then
            if i < 42 then
              if i < 41 then
                0xa09f9e9d9f9e9d9c9e9d9c9b9d9c9b9e9b9a99989695989799989b9a9c9b9a9d9a99989b9998979a98979a999b9a999ca1a09fa2a09f9ea19f9e9da0a2a1a0a3a7a6a5a4a2a5a4a3a1a09fa2a4a3a2a19ea1a09fa1a09fa2a09f9ea19fa2a1a09d9c9b9e9c9b9a9d9b9a999c9e9d9c9fa8a7a6a5a3a6a5a4a2a1a0a3a9a8a7aa
              else
                0xa2a1a09fa1a09f9ea09f9e9d9f9e9d9c9d9c9b9a9c9f9e9d9b9e9d9c9a9d9c9b9c9b9a99979a99989a9998979998979a9b9a999896999897959493969897969995949392949392919392919092919093908f8e918f8e8d908e8d908f91908f929796959492919493959497969897969996959497959493969493929597969598
            else
              if i < 43 then
                0xa9a8abaaa8a7aaa9abaaa9a8aaa9a8a7a4a3a6a5a3a2a5a4a6a5a8a7a5a4a7a6afaeadacaaa9acabb1b0b3b2b0afaeb1aeadacaba9a8abaaacabaaadafaeadb0a8a7a6a5a7a6a5a4a6a5a4a3a5a4a3a6a3a2a1a4a2a1a0a3a1a0a3a2a4a3a2a5a2a1a0a3a1a09fa2a09fa2a1a3a2a1a4a9a8a7aaa8a7a6a9a7a6a5a8aaa9a8ab
              else
                0xa3a2a5a4a2a1a4a3a5a4a3a2a4a3a2a19e9da09f9da09f9ea09fa2a19f9ea1a0a1a09f9e9c9f9e9d9f9ea1a09e9d9c9fa09f9e9d9b9e9d9c9a99989b9d9c9b9e9695989795949796989796959796959491909392908f929193929594929194939c9b9a99979699989e9da09f9d9c9b9e9b9a9998969598979998979a9c9b9a9d
          else
            if i < 46 then
              if i < 45 then
                0x8e8d908f8d8c8f8e908f8e8d8f8e8d8c89888b8a88878a898b8a8d8c8a898c8b949392918f8e91909695989795949396939291908e8d908f91908f92949392958d8c8b8a8c8b8a898b8a89888a89888b8887868987868588868588878988878a8f8e8d8c8a898c8b8d8c8b8e908f8e918e8d8c8f8d8c8b8e8c8b8a8d8f8e8d90
              else
                0x848386858386858486858887858483867f8281808285848385848786848382858a898c8b89888b8a8c8b8a898b8a8988898887868887868587868584868584877f7e81807e81807f81808382807f82817e7d807f7d807f7e807f82817f7e81808584878684838685878689888685888784838285838281848281848385848386
            else
              if i < 47 then
                0x9b9a9d9c9a999c9b9d9c9b9a9c9b9a99969598979594979698979a999796999899989796949796959796999896959497989796959396959492919093959493969a99989799989796989796959796959495949392949392959392959492959493949392918f9291908e8d8c8f91908f92939291908e91908f8d8c8b8e908f8e91
              else
                0x959493929093929193929594929190938c8f8e8d8f9291909291949391908f9297969998969598979998979698979695969594939594939294939291939291948c8b8e8d8b8e8d8c8e8d908f8d8c8b8e878a89888a8d8c8b8d8c8f8e8c8b8a8d9291949391909392949396959392959491908f92908f8e918f8e919092919093
      else
        if i < 56 then
          if i < 52 then
            if i < 50 then
              if i < 49 then
                0x5d5c5b5a5c5b5a595b5a59585a59585b5857565553525554565558575958575a5f5e5d5c5a595c5b61606362605f5e615e5d5c5f5d5c5b5e5c5b5a5d5f5e5d60646362615f6261605e5d5c5f61605f5e5b5e5d5c5e5d5c5f5d5c5b5e5c5f5e5d5a59585b5958575a585756595b5a595c65646362606362615f5e5d6066656467
              else
                0x5f5e5d5c5e5d5c5b5d5c5b5a5c5b5a595a595857595c5b5a585b5a59575a595859585756585756555756555456555457605f5e5d5b5e5d5c5a59585b5d5c5b5e5a59585759585756585756555756555855545352545756555352555456555457545352514f4e515052515453555453565b5a595c5a59585b5958575a5c5b5a5d
            else
              if i < 51 then
                0x6665686765646766686766656766656461606362605f626163626564626164636c6b6a69676669686e6d706f6d6c6b6e6b6a6968666568676968676a6c6b6a6d65646362646362616362616062616063605f5e615f5e5d605e5d605f61605f626766656462616463656467666867666966656467656463666463626567666568
              else
                0x605f62615f5e61606261605f61605f5e5b5a5d5c5a5d5c5b5d5c5f5e5c5b5e5d6665646361606362646366656362616465646362605f62615f5e5d60626160635b5a5d5c5a595c5b5d5c5b5a5c5b5a59565558575558575658575a595756595861605f5e5c5b5e5d6362656462616063605f5e5d5b5a5d5c5e5d5c5f61605f62
          else
            if i < 54 then
              if i < 53 then
                0x676669686669686769686b6a68676a69666568676564676668676a69676669686d6c6f6e6c6b6e6d6f6e71706e6d706f6c6b6a6d6b6a696c6a696c6b6d6c6b6e6665646365686766646766656366656465646362646362656362656466656467646362615f5e61606261646365646366676a69686a69686b6968676a686b6a69
              else
                0x55585756585b5a595b5a5d5c5a59585b5c5f5e5d5f6261606261646361605f625f5e61605e5d605f61606362605f62615e5d5c5f5d5c5b5e5c5b5e5d5f5e5d60686b6a696b6e6d6c6a6d6c6b696c6b6a6f7271707679787775747776747372756e71706f7170737274737675737271746d706f6e706f6e716f6e6d706e71706f
            else
              if i < 55 then
                0x58575a59575659585a59585759585756535255545251545355545756545356555e5d5c5b59585b5a605f62615f5e5d605d5c5b5a58575a595b5a595c5e5d5c5f575655545655545355545352545352555251505351504f52504f5251535251545958575654535655575655585a59585b5857565957565558565554575958575a
              else
                0x4e4d504f4d504f4e504f52514f4e4d50494c4b4a4c4f4e4d4f4e51504e4d4c4f54535655535255545655545355545352535251505251504f51504f4e504f4e5145484746484b4a494b4a4d4c4a49484b4c4f4e4d535655545251545351504f524f4e51504e4d504f51505352504f52514e4d4c4f4d4c4b4e4c4b4e4d4f4e4d50
        else
          if i < 60 then
            if i < 58 then
              if i < 57 then
                0x6665686765646766686766656766656461606362606362616362656462616463646362615f6261606261646361605f62636261605e61605f5d5c5b5e605f5e616564636264636261636261606261605f605f5e5d5f6261605e61605f5d605f5e5f5e5d5c5a5d5c5b5958575a5c5b5a5d6665646361646362605f5e6167666568
              else
                0x747372716f7271706e6d706f6d6c6b6a6b6e6d6c6e71706f6d6c6f6e6c6b6a696a696c6b69686b6a6c6b6a696b6a696869686766686766656766656466656463676a69686a6d6c6b69686b6a6867666566696867696c6b6a686b6a69676a69686564676664676665676669686665686764636261636665646265646361646362
            else
              if i < 59 then
                0x737275747271747375747372747372716e6d706f6d706f6e706f72716f6e717071706f6e6c6f6e6d6f6e71706e6d6c6f706f6e6d6b6e6d6c6a69686b6d6c6b6e7271706f71706f6e706f6e6d6f6e6d6c6d6c6b6a6c6f6e6d6b6e6d6c6a6d6c6b6c6b6a69676a69686a6968676968676a6b6a6968666968676564636668676669
              else
                0x757473727073727173727574727170736c6f6e6d6f7271707271747371706f727776797876757877797877767877767576757473757473727473727173727170686b6a696b6e6d6c6e6d706f6d6c6b6e676a69686a6d6c6b6d6c6f6e6c6b6a6d7271747371707372747376757372757471706f6e706f6e716f6e71706e71706f
          else
            if i < 62 then
              if i < 61 then
                0x747376757376757476757877757473766f7271707271747375747776747372757a797c7b79787b7a7c7b7e7d7b7a7d7c7978777a78777679777679787a79787b737271707275747371707372706f6e6d6e71706f71706f72706f72716f7271706d6c6f6e6c6b6e6d6f6e71706e6d706f6c6b6a696b6e6d6c6a6d6c6b696c6b6a
              else
                0x666568676568676668676a6967666968696c6b6a6c6f6e6d6f6e71706e6d6c6f6c6b6e6d6b6a6d6c6e6d706f6d6c6f6e6b6a696c6a69686b69686b6a6c6b6a6d6d706f6e707372717372757472717073747776757b7e7d7c7a797c7b7978777a777679787675787779787b7a78777a7976757477757473767473767577767578
            else
              if i < 63 then
                0x7d7c7b7a787b7a797b7a7d7c7a79787b74777675777a79787a797c7b7978777a7f7e81807e7d807f81807f7e807f7e7d7e7d7c7b7d7c7b7a7c7b7a797b7a797c7c7b7a79777a79787675787775747372737675747679787775747776747372717271747371707372747372717372717071706f6e706f6e6d6f6e6d6c6e6d6c6b
              else
                0x878685848285848385848786848382857e81807f8184838284838685838281848584878684838685878685848685848384838281838281808281807f81807f7e7a7d7c7b7d807f7e7c7f7e7d7b7e7d7c797c7b7a7c7f7e7d7f7e81807e7d7c7f807f82817f82818082818483818083827f7e7d7c7e81807f7d807f7e7c7f7e7d
  else
    if i < 96 then
      if i < 80 then
        if i < 72 then
          if i < 68 then
            if i < 66 then
              if i < 65 then
                0x989796959396959492919093959493928f9291909291909391908f92909392918e8d8c8f8d8c8b8e8c8b8a8d8f8e8d909998979694979695939291949a99989b9b9a99989a9d9c9b99989b9a989796959ea1a09fa1a09fa2a09f9ea19fa2a1a09d9c9b9e9c9b9a9d9b9a9d9c9e9d9c9f9c9b9a999b9e9d9c9a999c9b9d9c9b9e
              else
                0x96959493959897969493969593929190999c9b9a9c9f9e9d9b9e9d9c9a9d9c9b98979a99979a99989a999c9b99989b9a9796959496999897959497969497969599989796989b9a9997969998969594939c9f9e9d9f9e9da09e9d9c9f9da09f9e9b9a999c9a99989b99989b9a9c9b9a9d9a999897999c9b9a98979a999b9a999c
            else
              if i < 67 then
                0x81807f7e807f7e7d7f7e7d7c7e7d7c7f7c7b7a79777679787a797c7b7d7c7b7e838281807e7d807f85848786848382858281808381807f82807f7e8183828184888786858386858482818083858483827f8281808281808381807f82808382817e7d7c7f7d7c7b7e7c7b7a7d7f7e7d808988878684878685838281848a89888b
              else
                0x838281808281807f81807f7e807f7e7d7e7d7c7b7d807f7e7c7f7e7d7b7e7d7c7d7c7b7a7c7b7a797b7a79787a79787b848382817f8281807e7d7c7f81807f827e7d7c7b7d7c7b7a7c7b7a797b7a797c79787776787b7a79777679787a79787b7877767573727574767578777978777a7f7e7d807e7d7c7f7d7c7b7e807f7e81
          else
            if i < 70 then
              if i < 69 then
                0x8a898c8b898c8b8a8c8b8a898b8a898c8988878684838685878689888a89888b8887868583828584868588878988878a8f8e8d908e8d8c8f8d8c8b8e908f8e9189888786888b8a8987868988868584838c8f8e8d8f8e8d908e8d8c8f8d908f8e8b8a898c8a89888b89888b8a8c8b8a8d8a898887898c8b8a88878a898b8a898c
              else
                0x84838281838685848281848381807f7e878a89888a8d8c8b898c8b8a888b8a89868588878588878688878a8987868988858483828487868583828584828584838b8e8d8c8e91908f8d908f8e8c8f8e8d8e8d8c8b8d908f8e8c8b8e8d8f8e8d908d8c8b8a88878a898b8a8d8c8e8d8c8f90939291939291949291909391949392
            else
              if i < 71 then
                0x8f8e91908e91908f91908f8e908f8e8d8e8d8c8b8d908f8e8c8f8e8d8b8e8d8c8d8c8b8a8c8b8a898b8a89888a89888b949392918f9291908e8d8c8f91908f928e8d8c8b8d908f8e8c8b8e8d8b8a898891908f8e909392918f9291908e91908f908f8e8d8f8e8d8c8e8d8c8b8d8c8b8e8f8e8d8c8e8d8c8b8d8c8b8a8c8b8a8d
              else
                0x95949392909392918f8e91908e8d8c8b8c8f8e8d8f9291908e91908f8d908f8e8b8a8d8c8a8d8c8b8d8c8f8e8c8b8e8d8a898887898c8b8a88878a898786858490939291939695949291949391908f8e979a99989a9d9c9b999c9b9a989b9a99969598979598979698979a999796999895949392949796959392959492959493
        else
          if i < 76 then
            if i < 74 then
              if i < 73 then
                0xa1a09f9ea09f9e9d9f9e9d9c9e9d9c9f9c9b9a99979699989a999c9b9d9c9b9ea3a2a1a09e9da09fa1a0a3a2a4a3a2a5a2a1a0a3a1a09fa2a09f9ea1a3a2a1a4b0afaeadabaeadacaaa9a8abadacabaaa7aaa9a8aaa9a8aba9a8a7aaa8abaaa9a6a5a4a7a5a4a3a6a4a3a2a5a7a6a5a8b1b0afaeacafaeadabaaa9acb2b1b0b3
              else
                0xabaaa9a8aaa9a8a7a9a8a7a6a8a7a6a5a6a5a4a3a5a8a7a6a4a7a6a5a3a6a5a4a5a4a3a2a4a3a2a1a3a2a1a0a2a1a0a3acabaaa9a7aaa9a8a6a5a4a7a9a8a7a6a2a1a09fa1a4a3a2a0a3a2a19fa2a1a0a1a09f9ea09f9ea19f9ea1a0a2a1a0a3a09f9e9d9b9a9d9c9e9da09fa1a09fa2a3a6a5a4a6a5a4a7a5a4a3a6a4a7a6a5
            else
              if i < 75 then
                0xb2b1b4b3b1b0b3b2b4b3b2b1b3b2b1b0adacafaeacabaeadafaeb1b0aeadb0afb8b7b6b5b3b2b5b4bab9bcbbb9b8b7bab7b6b5b4b2b1b4b3b5b4b3b6b8b7b6b9b1b0afaeb0afaeadafaeadacaeadacafacabaaadabaaa9acaaa9acabadacabaeb3b2b1b0aeadb0afb1b0afb2b4b3b2b5b2b1b0b3b1b0afb2b0afaeb1b3b2b1b4
              else
                0xacabaeadabaaadacaeadacabadacabaaa7a6a9a8a6a9a8a7a9a8abaaa8a7aaa9aeadb0afadacafaeb0afaeadafaeadacadacabaaacabaaa9abaaa9a8aaa9a8aba3a2a5a4a2a5a4a3a5a4a7a6a4a3a6a5a2a1a4a3a1a0a3a2a4a3a6a5a3a2a5a4a9a8abaaa8a7aaa9abaaadacaaa9acaba8a7a6a9a7a6a5a8a6a5a8a7a9a8a7aa
          else
            if i < 78 then
              if i < 77 then
                0x97969998969598979998979698979695929194939190939294939695939295949d9c9b9a98979a999f9ea1a09e9d9c9f9c9b9a99979699989a99989b9d9c9b9e9695949395949392949392919392919491908f8e908f8e918f8e919092919093908f8e8d8b8a8d8c8e8d908f91908f9297969598969594979594939698979699
              else
                0x85848786848786858786898886858887888b8a898b8e8d8c8e8d908f8d8c8b8e8b8a8d8c8a898c8b8d8c8f8e8c8b8e8d8a89888b8988878a88878a898b8a898c8c8f8e8d8f9291909291949391908f928f8e91908e91908f91909392908f9291969598979594979698979a999796999895949396949392959392959496959497
            else
              if i < 79 then
                0x9c9b9e9d9b9a9d9c9e9d9c9b9d9c9b9a979699989695989799989b9a98979a99a2a1a09f9d9c9f9ea09fa2a19f9e9da0a1a09f9e9c9b9e9d9b9a999c9e9d9c9f9b9a99989a999897999897969897969596959493959493969493969593969594959493929493929193929190929190939c9b9a99979a9998969594979998979a
              else
                0x969594939194939294939695939291948d908f8e90939291939295949291909398979a99979699989a999c9b99989b9a9796959896959497959497969897969991949392949796959796999896959497989b9a999b9e9d9c9e9da09f9d9c9b9e9b9a9d9c9a999c9b9d9c9f9e9c9b9e9d9a99989b9998979a98979a999b9a999c
      else
        if i < 88 then
          if i < 84 then
            if i < 82 then
              if i < 81 then
                0xaeadacabadacabaaacabaaa9abaaa9aca9a8a7a6a8a7a6a9a7a6a9a8aaa9a8aba8a7a6a5a3a2a5a4a6a5a8a7a9a8a7aaafaeadb0aeadacafadacabaeb0afaeb1b1b0afaeb0b3b2b1afaeb1b0aeadacabb4b7b6b5b7b6b5b8b6b5b4b7b5b8b7b6b3b2b1b4b2b1b0b3b1b0afb2b4b3b2b5b2b1b0afb1b4b3b2b0afb2b1b3b2b1b4
              else
                0xacabaaa9abaeadacaaa9acaba9a8a7a6afb2b1b0b2b5b4b3b1b4b3b2b0b3b2b1aeadb0afadb0afaeb0afaeadafaeadb0adacabaaacafaeadabaaadacaaa9a8a7afaeadacaeb1b0afadb0afaeacafaeadaeadacabadb0afaeacabaeadafaeadb0adacabaaa8a7aaa9abaaadacaeadacafb0b3b2b1b3b2b1b4b2b1b0b3b1b4b3b2
            else
              if i < 83 then
                0xbfbec1c0bebdc0bfc1c0bfbec0bfbebdbab9bcbbb9b8bbbabcbbbebdbbbabdbcc5c4c3c2c0bfc2c1c7c6c9c8c6c5c4c7c4c3c2c1bfbec1c0c2c1c0c3c5c4c3c6bebdbcbbbdbcbbbabcbbbab9bbbab9bcb9b8b7b6b8b7b6b9b7b6b9b8bab9b8bbb8b7b6b5b3b2b5b4b6b5b8b7b9b8b7babfbebdc0bebdbcbfbdbcbbbec0bfbec1
              else
                0xadacafaeacafaeadafaeb1b0aeadb0afb0b3b2b1b3b6b5b4b6b5b8b7b5b4b3b6b3b2b5b4b2b1b4b3b5b4b7b6b4b3b6b5b2b1b0b3b1b0afb2b0afb2b1b3b2b1b4b0afb2b1afb2b1b0b2b1b4b3b1b0b3b2afaeb1b0aeb1b0afb1b0b3b2b0afb2b1b6b5b8b7b5b4b7b6b8b7bab9b7b6b9b8b5b4b3b6b4b3b2b5b3b2b5b4b6b5b4b7
          else
            if i < 86 then
              if i < 85 then
                0xc0bfc2c1bfc2c1c0c2c1c4c3c1c0c3c2bfbec1c0bec1c0bfc1c0c3c2c0bfc2c1c6c5c8c7c5c4c7c6c8c7cac9c7c6c9c8c5c4c3c6c4c3c2c5c3c2c5c4c6c5c4c7bfbebdbcbec1c0bfbdc0bfbebcbfbebdbebdbcbbbdc0bfbebcbbbebdbfbebdc0bdbcbbbab8b7bab9bbbabdbcbebdbcbfc0c3c2c1c3c2c1c4c2c1c0c3c1c4c3c2
              else
                0xaeb1b0afb1b4b3b2b0b3b2b1afb2b1b0b5b8b7b6bcbfbebdbbbabdbcbab9b8bbb4b7b6b5b7b6b9b8bab9bcbbb9b8b7bab3b6b5b4b6b5b4b7b5b4b3b6b4b7b6b5c1c4c3c2c4c7c6c5c3c6c5c4c2c5c4c3c8cbcac9cfd2d1d0cecdd0cfcdcccbcec7cac9c8cac9cccbcdcccfcecccbcacdc6c9c8c7c9c8c7cac8c7c6c9c7cac9c8
            else
              if i < 87 then
                0x9d9c9f9e9c9f9e9d9f9ea1a09e9da09fa0a3a2a1a3a6a5a4a6a5a8a7a5a4a3a6a3a2a5a4a2a1a4a3a5a4a7a6a4a3a6a5a2a1a0a3a1a09fa2a09fa2a1a3a2a1a49c9b9a999b9e9d9c9a999c9b999897969fa2a1a0a2a5a4a3a1a0a3a2a0a3a2a19e9da09f9d9c9f9ea09fa2a19f9ea1a09d9c9b9a9c9f9e9d9b9a9d9c9a9d9c9b
              else
                0x979695949699989795989796949796959a9d9c9ba1a4a3a2a09fa2a19f9e9da0999c9b9a9c9b9e9d9f9ea1a09e9d9c9f989b9a999b9a999c9a99989b999c9b9a9ea1a09fa1a4a3a2a0a3a2a19fa2a1a0a5a8a7a6acafaeadabaaadacaaa9a8aba4a7a6a5a7a6a9a8aaa9acaba9a8a7aaa3a6a5a4a6a5a4a7a5a4a3a6a4a7a6a5
        else
          if i < 92 then
            if i < 90 then
              if i < 89 then
                0x676669686669686769686b6a68676a696a6d6c6b6d706f6e706f72716f6e6d706d6c6f6e6c6b6e6d6f6e71706e6d706f6c6b6a6d6b6a696c6a696c6b6d6c6b6e66656463656867666463666563626160696c6b6a6c6f6e6d6b6e6d6c6a6d6c6b68676a69676a69686a696c6b69686b6a67666564666968676564676668676669
              else
                0x75747372707372716f6e71706e6d6c6b6c6f6e6d6f7271706e71706f6d706f6e6b6a6d6c6a6d6c6b6d6c6f6e6c6b6e6d6a696867696c6b6a68676a6967666564686b6a696b6e6d6c6a6d6c6b696c6b6a6f7271707679787775747776747372756e71706f7170737274737675737271746d706f6e706f6e716f6e6d706e71706f
            else
              if i < 91 then
                0x7c7b7e7d7b7a7d7c7e7d7c7b7d7c7b7a777679787675787779787b7a78777a798281807f7d7c7f7e848386858382818481807f7e7c7b7e7d7f7e7d80828180837b7a79787a7978777978777678777679767574777574737674737675777675787d7c7b7a78777a797b7a797c7e7d7c7f7c7b7a7d7b7a797c7a79787b7d7c7b7e
              else
                0x767574737174737274737675737271746d706f6e70737271737275747271707378777a79777679787a7978777978777677767574767574737574737274737275696c6b6a6c6f6e6d6f6e71706e6d6c6f70737271777a79787675787775747376737275747271747375747776747376757271707371706f72706f727173727174
          else
            if i < 94 then
              if i < 93 then
                0x7d7c7f7e7c7f7e7d7f7e81807e7d807f80838281838285848685888785848386838285848281848385848786848386858281808381807f82807f8281838281847c7b7a797b7e7d7c7a7d7c7b797c7b7a7f8281808281808381807f82808382817e7d7c7f7d7c7b7e7c7b7e7d7f7e7d807d807f7e807f7e817f7e7d807e81807f
              else
                0x777675747679787775787776747776757a7d7c7b7d807f7e7c7f7e7d7b7e7d7c79787b7a787b7a797b7a7d7c7a797c7b78777675777a797876797877757877767e81807f81848382808382817f828180858887868c8f8e8d8b8a8d8c8a89888b84878685878689888a898c8b8988878a83868584868584878584838684878685
            else
              if i < 95 then
                0x7e7d7c7b797c7b7a7c7b7e7d7b7a797c75787776787b7a797b7a7d7c7a79787b807f82817f7e818082818483818083827f7e7d807e7d7c7f7d7c7f7e807f7e817d7c7b7a787b7a79777679787675747374777675777a79787679787775787776737275747275747375747776747376757271706f71747372706f72716f6e6d6c
              else
                0x88878685878a89888689888785888786878a89888a8d8c8b898c8b8a888b8a89868588878588878688878a89878685888584838284878685838281848281807f7f7e7d7c7e81807f7d807f7e7c7f7e7d82858483898c8b8a88878a89878685888184838284838685878689888685848780838281838281848281808381848382
    else
      if i < 112 then
        if i < 104 then
          if i < 100 then
            if i < 98 then
              if i < 97 then
                0x9998979698979695979695949695949394939291939695949295949391949392939291908e91908f8d8c8b8e908f8e919a99989795989796949392959b9a999ca8a7a6a5a7a6a5a4a6a5a4a3a5a4a3a2a3a2a1a0a2a5a4a3a1a4a3a2a0a3a2a1a2a1a09fa1a09f9ea09f9e9d9f9e9da0a1a09f9ea09f9e9d9f9e9d9c9e9d9c9f
              else
                0xa7a6a5a4a6a5a4a3a5a4a3a2a4a3a2a1a2a1a09fa1a4a3a2a0a3a2a19fa2a1a0a1a09f9ea09f9e9d9f9e9d9c9e9d9c9fa09f9e9d9f9e9d9c9e9d9c9b9d9c9b9e9a999897999c9b9a98979a99979695949da09f9ea09f9ea19f9e9da09ea1a09f9c9b9a9d9b9a999c9a999c9b9d9c9b9e9b9a99989a9d9c9b99989b9a9c9b9a9d
            else
              if i < 99 then
                0x8a898c8b89888b8a8c8b8a898b8a89888584878684878685878689888685888788878685838685848685888785848386878685848285848381807f82848382858988878688878685878685848685848384838281838685848285848381848382838281807e81807f7d7c7b7e807f7e818a89888785888786848382858b8a898c
              else
                0x98979695939695949291949391908f8e8f9291909295949391909392908f8e8d8e8d908f8d8c8f8e908f8e8d8f8e8d8c8d8c8b8a8c8b8a898b8a89888a8988878b8e8d8c8e91908f8d8c8f8e8c8b8a898a8d8c8b8d908f8e8c8f8e8d8b8e8d8c89888b8a888b8a898b8a8d8c8a898c8b88878685878a89888689888785888786
          else
            if i < 102 then
              if i < 101 then
                0x8b8a8d8c8a8d8c8b8d8c8f8e8c8b8e8d8e91908f91949392949396959392919491909392908f92919392959492919493908f8e918f8e8d908e8d908f91908f928a898887898c8b8a88878a89878685848d908f8e909392918f9291908e91908f8c8b8e8d8b8e8d8c8e8d908f8d8c8f8e8b8a89888a8d8c8b89888b8a8c8b8a8d
              else
                0x9998979694979695939295949291908f909392919396959492959493919493928f8e91908e91908f91909392908f92918e8d8c8b8d908f8e8c8b8e8d8b8a89888c8f8e8d8f9291908e91908f8d908f8e939695949a9d9c9b99989b9a98979699929594939594979698979a999796959891949392949392959392919492959493
            else
              if i < 103 then
                0x9c9b9a99979a99989a999c9b99989796939695949699989799989b9a9897969596959897959497969897969597969594959493929493929193929190929190939b9a99989699989795949796949392919295949395989796949396959392919091909392908f9291939291909291908f908f8e8d8f8e8d8c8e8d8c8b8d8c8b8e
              else
                0xa6a5a4a3a1a4a3a2a09fa2a19f9e9d9c9da09f9ea0a3a2a19f9ea1a09e9d9c9b9c9b9e9d9b9a9d9c9e9d9c9b9d9c9b9a9b9a99989a99989799989796989796959d9c9b9a9c9f9e9d9b9a9d9c9a999897989b9a999b9e9d9c9a9d9c9b999c9b9a979699989699989799989b9a98979a9996959493959897969497969593969594
        else
          if i < 108 then
            if i < 106 then
              if i < 105 then
                0xaeadacabadacabaaacabaaa9abaaa9a8a9a8a7a6a8a7aaa9a7aaa9a8a6a9a8a7a8a7a6a5a3a6a5a4a6a5a4a3a5a4a3a6a7a6a5a4a2a5a4a3a1a09fa2a4a3a2a5b1b0afaeb0afaeadafaeadacaeadacabacabaaa9abaeadacaaadacaba9acabaaabaaa9a8a6a9a8a7a5a4a3a6a8a7a6a9b2b1b0afadb0afaeacabaaadb3b2b1b4
              else
                0xb4b3b2b1b3b2b1b0b2b1b0afb1b0afaeafaeadacaeb1b0afadb0afaeacafaeadaeadacaba9acabaaacabaaa9abaaa9acadacabaaa8abaaa9a7a6a5a8aaa9a8a7a7a6a5a4a6a5a4a3a5a4a3a2a4a3a2a5a2a1a0a3a1a09fa2a09fa2a1a3a2a1a4a9a8a7a6a4a3a6a5a7a6a9a8aaa9a8aba8a7a6a5a7a6a5a8a6a5a4a7a5a8a7a6
            else
              if i < 107 then
                0xbbbabdbcbab9bcbbbdbcbbbabcbbbab9b6b5b8b7b5b4b7b6b8b7bab9b7b6b9b8bdbcbbbab8bbbab9bbbabdbcbab9b8bbbcbbbab9b7bab9b8b6b5b4b7b9b8b7babab9b8b7b9b8b7b6b8b7b6b5b7b6b5b8b5b4b3b6b4b3b2b5b3b2b5b4b6b5b4b7b4b3b2b5b3b2b1b4b2b1b0b3b5b4b3b6b7b6b5b4b2b5b4b3b1b0afb2b4b3b2b5
              else
                0xb5b4b7b6b4b3b6b5b7b6b5b4b6b5b4b3b0afb2b1afb2b1b0b2b1b4b3b1b0b3b2b3b2b1b0aeb1b0afb1b0b3b2b0afaeb1b2b1b0afadb0afaeacabaaadafaeadb0a8a7aaa9a7a6a9a8aaa9a8a7a9a8a7a6a3a2a5a4a2a1a4a3a5a4a7a6a4a3a6a5aeadacaba9a8abaab0afb2b1afaeadb0adacabaaa8a7aaa9abaaa9acaeadacaf
          else
            if i < 110 then
              if i < 109 then
                0xa09fa2a19f9ea1a0a2a1a09fa1a09f9e9b9a9d9c9a999c9b9d9c9f9e9c9b9e9da6a5a4a3a1a0a3a2a8a7aaa9a7a6a5a8a5a4a3a2a09fa2a1a3a2a1a4a6a5a4a79f9e9d9c9e9d9c9b9d9c9b9a9c9b9a9d9a99989b9998979a98979a999b9a999ca1a09f9e9c9b9e9d9f9e9da0a2a1a0a3a09f9ea19f9e9da09e9d9c9fa1a09fa2
              else
                0x9a9998979598979698979a9997969598919493929497969597969998969594979c9b9e9d9b9a9d9c9e9d9c9b9d9c9b9a9b9a99989a99989799989796989796998d908f8e909392919392959492919093949796959b9e9d9c9a999c9b9998979a979699989695989799989b9a98979a9996959497959493969493969597969598
            else
              if i < 111 then
                0xadacafaeacabaeadafaeadacaeadacaba8a7aaa9a7a6a9a8aaa9acaba9a8abaaabaaa9a8a6a9a8a7a9a8abaaa8a7a6a9aaa9a8a7a5a8a7a6a4a3a2a5a7a6a5a8acabaaa9abaaa9a8aaa9a8a7a9a8a7a6a7a6a5a4a6a5a4a7a5a4a7a6a4a7a6a5a6a5a4a3a1a4a3a2a09f9ea1a3a2a1a4a5a4a3a2a0a3a2a19f9e9da0a2a1a0a3
              else
                0xa7a6a5a4a2a5a4a3a5a4a7a6a4a3a2a59ea1a09fa1a4a3a2a4a3a6a5a3a2a1a4a9a8abaaa8a7aaa9abaaa9a8aaa9a8a7a8a7a6a5a7a6a5a4a6a5a4a3a5a4a3a69e9da09f9da09f9ea09fa2a19f9e9da0999c9b9a9c9f9e9d9f9ea1a09e9d9c9fa4a3a6a5a3a2a5a4a6a5a8a7a5a4a7a6a3a2a1a4a2a1a0a3a1a0a3a2a4a3a2a5
      else
        if i < 120 then
          if i < 116 then
            if i < 114 then
              if i < 113 then
                0xb3b2b5b4b2b5b4b3b5b4b3b2b4b3b2b5b2b1b0b3b1b0afb2b0afb2b1b3b2b1b4b9b8b7b6b4b3b6b5b7b6b9b8bab9b8bbb8b7b6b9b7b6b5b8b6b5b4b7b9b8b7bab2b1b0afb1b4b3b2b0afb2b1afaeadacb5b8b7b6b8b7b6b9b7b6b5b8b6b9b8b7b4b3b2b5b3b2b1b4b2b1b4b3b5b4b3b6b3b2b1b0b2b5b4b3b1b0b3b2b4b3b2b5
              else
                0xb5b4b3b2b4b7b6b5b3b2b5b4b2b1b0afb0b3b2b1b3b6b5b4b2b5b4b3b1b4b3b2afaeb1b0aeb1b0afb1b0b3b2b0afb2b1aeadacabadb0afaeacabaeadabaaa9a8b4b7b6b5b7bab9b8b6b9b8b7b5b8b7b6bbbebdbcbec1c0bfbdbcbfbec0bfbec1babdbcbbb9b8bbbabcbbbebdbfbebdc0b9bcbbbabcbbbabdbbbab9bcbabdbcbb
            else
              if i < 115 then
                0xc0bfc2c1bfbec1c0c2c1c0bfc1c0bfbebbbabdbcbab9bcbbbdbcbfbebcbbbebdc6c5c4c3c1c0c3c2c8c7cac9c7c6c5c8c5c4c3c2c0bfc2c1c3c2c1c4c6c5c4c7bfbebdbcbebdbcbbbdbcbbbabcbbbabdbab9b8bbb9b8b7bab8b7bab9bbbab9bcc1c0bfbebcbbbebdbfbec1c0c2c1c0c3c0bfbec1bfbebdc0bebdbcbfc1c0bfc2
              else
                0xb6b5b8b7b5b8b7b6b8b7bab9b7b6b5b8b1b4b3b2b4b7b6b5b7b6b9b8b6b5b4b7bcbbbebdbbbabdbcbebdc0bfbdbcbfbebbbab9bcbab9b8bbb9b8bbbabcbbbabdb5b8b7b6b8bbbab9bbbabdbcbab9b8bbbcbfbebdbfc2c1c0c2c1c4c3c1c0bfc2bfbec1c0bebdc0bfc1c0c3c2c0bfc2c1bebdbcbfbdbcbbbebcbbbebdbfbebdc0
          else
            if i < 118 then
              if i < 117 then
                0xc1c0c3c2c0c3c2c1c3c2c5c4c2c1c4c3c4c7c6c5c7cac9c8cac9cccbc9c8c7cac7c6c9c8c6c5c8c7c9c8cbcac8c7cac9c6c5c4c7c5c4c3c6c4c3c6c5c7c6c5c8c0bfbebdbfc2c1c0bec1c0bfbdc0bfbec3c6c5c4c6c9c8c7c5c4c7c6c8c7c6c9c2c5c4c3c1c0c3c2c4c3c6c5c7c6c5c8c1c4c3c2c4c3c2c5c3c2c1c4c2c5c4c3
              else
                0xb7bab9b8babdbcbbb9bcbbbab8bbbab9bec1c0bfc5c8c7c6c4c3c6c5c3c2c1c4bdc0bfbec0bfc2c1c3c2c5c4c2c1c0c3bcbfbebdbfbebdc0bebdbcbfbdc0bfbec2c5c4c3c5c8c7c6c4c7c6c5c3c6c5c4c9cccbcad0d3d2d1cfced1d0cecdcccfc8cbcac9cbcacdcccecdd0cfcdcccbcec7cac9c8cac9c8cbc9c8c7cac8cbcac9
            else
              if i < 119 then
                0xaeadb0afadb0afaeb0afb2b1afaeadb0a9acabaaacafaeadafaeb1b0aeadacafb4b3b6b5b3b2b5b4b6b5b8b7b5b4b7b6b3b2b1b4b2b1b0b3b1b0b3b2b4b3b2b5adacabaaacafaeadabaaadacaaa9a8a7a8abaaa9abaeadacaaadacaba9acabaaa7a6a9a8a6a9a8a7a9a8abaaa8a7aaa9a6a5a4a3a5a8a7a6a4a7a6a5a3a6a5a4
              else
                0xa8a7a6a5a7aaa9a8a6a9a8a7a5a8a7a6abaeadacaeb1b0afadb0afaeacafaeadaaa9acaba9acabaaacabaeadabaaadaca9a8a7a6a8abaaa9a7aaa9a8a6a9a8a7afb2b1b0b2b5b4b3b1b4b3b2b0b3b2b1b6b9b8b7bdc0bfbebcbbbebdbbbab9bcb5b8b7b6b8b7bab9bbbabdbcbab9b8bbb4b7b6b5b7b6b5b8b6b5b4b7b5b8b7b6
        else
          if i < 124 then
            if i < 122 then
              if i < 121 then
                0xc0bfc2c1bfbec1c0c2c1c0bfc1c0bfbebbbabdbcbabdbcbbbdbcbfbebcbbbebdbebdbcbbb9bcbbbabcbbbab9bbbab9bcbdbcbbbab8bbbab9b7b6b5b8bab9b8bbbfbebdbcbebdbcbbbdbcbbbabcbbbab9bab9b8b7b9bcbbbab8bbbab9b7bab9b8b9b8b7b6b8b7b6b5b7b6b5b4b6b5b4b7b8b7b6b5b7b6b5b4b6b5b4b3b5b4b3b6
              else
                0xcecdcccbc9cccbcac8c7cac9c7c6c5c4c5c8c7c6c8cbcac9c7c6c9c8c6c5c4c3c4c3c6c5c3c2c5c4c6c5c4c3c5c4c3c2c3c2c1c0c2c1c0bfc1c0bfbec0bfbebdc1c4c3c2c4c7c6c5c3c2c5c4c2c1c0bfc0c3c2c1c3c6c5c4c2c5c4c3c1c4c3c2bfbec1c0bec1c0bfc1c0c3c2c0bfc2c1bebdbcbbbdc0bfbebcbfbebdbbbebdbc
            else
              if i < 123 then
                0xcdcccfcecccbcecdcfcecdcccecdcccbc8c7cac9c7cac9c8cac9cccbc9c8cbcacbcac9c8c6c9c8c7c9c8cbcac8c7c6c9cac9c8c7c5c8c7c6c4c3c2c5c7c6c5c8cccbcac9cbcac9c8cac9c8c7c9c8c7c6c7c6c5c4c6c9c8c7c5c8c7c6c4c7c6c5c6c5c4c3c1c4c3c2c4c3c2c1c3c2c1c4c5c4c3c2c0c3c2c1bfbebdc0c2c1c0c3
              else
                0xcfcecdcccacdcccbcdcccfcecccbcacdc6c9c8c7c9cccbcacccbcecdcbcac9ccd1d0d3d2d0cfd2d1d3d2d1d0d2d1d0cfd0cfcecdcfcecdcccecdcccbcdcccbcac2c5c4c3c5c8c7c6c8c7cac9c7c6c5c8c1c4c3c2c4c7c6c5c7c6c9c8c6c5c4c7cccbcecdcbcacdcccecdd0cfcdcccfcecbcac9c8cac9c8cbc9c8cbcac8cbcac9
          else
            if i < 126 then
              if i < 125 then
                0xcecdd0cfcdd0cfced0cfd2d1cfcecdd0c9cccbcacccfcecdcfced1d0cecdcccfd4d3d6d5d3d2d5d4d6d5d8d7d5d4d7d6d3d2d1d4d2d1d0d3d1d0d3d2d4d3d2d5cdcccbcacccfcecdcbcacdcccac9c8c7c8cbcac9cbcecdcccacdcccbc9cccbcac7c6c9c8c6c9c8c7c9c8cbcac8c7cac9c6c5c4c3c5c8c7c6c4c7c6c5c3c6c5c4
              else
                0xd0cfcecdcfd2d1d0ced1d0cfcdd0cfced3d6d5d4d6d9d8d7d5d8d7d6d4d7d6d5d2d1d4d3d1d4d3d2d4d3d6d5d3d2d5d4d1d0cfced0d3d2d1cfced1d0cecdcccbcfd2d1d0d2d5d4d3d1d4d3d2d0d3d2d1d6d9d8d7dde0dfdedcdbdedddbdad9dcd5d8d7d6d8d7dad9dbdadddcdad9d8dbd4d7d6d5d7d6d5d8d6d5d4d7d5d8d7d6
            else
              if i < 127 then
                0xd7d6d5d4d2d5d4d3d5d4d7d6d4d3d2d5ced1d0cfd1d4d3d2d4d3d6d5d3d2d1d4d9d8dbdad8d7dad9dbdad9d8dad9d8d7d8d7d6d5d7d6d5d4d6d5d4d3d5d4d3d6d6d5d4d3d1d4d3d2d0cfd2d1cfcecdcccdd0cfced0d3d2d1cfced1d0cecdcccbcccbcecdcbcacdcccecdcccbcdcccbcacbcac9c8cac9c8c7c9c8c7c6c8c7c6c5
              else
                0xe9e8e7e6e4e7e6e5e3e2e5e4e2e1e0dfe0e3e2e1e3e6e5e4e2e1e4e3e1e0dfdedfdee1e0dedde0dfe1e0dfdee0dfdedddedddcdbdddcdbdadcdbdad9dbdad9d8d8d7d6d5d7dad9d8d6d9d8d7d5d8d7d6dbdedddcdee1e0dfdde0dfdedcdfdedddad9dcdbd9dcdbdadcdbdedddbdadddcd9d8d7d6d8dbdad9d7dad9d8d6d9d8d7

/-- Finite-state distances from the initial tower on peg 0 for 7 disks. -/
def dist7 (x : Nat) : Nat :=
  (word7 (x / 128) >>> (8 * (x % 128))) % 256

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_0 : Holds (HanoiCert.edgeOK 7 dist7) 0 (0 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 0) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_1 : Holds (HanoiCert.edgeOK 7 dist7) 128 (128 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 128) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_2 : Holds (HanoiCert.edgeOK 7 dist7) 256 (256 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 256) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_3 : Holds (HanoiCert.edgeOK 7 dist7) 384 (384 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 384) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_4 : Holds (HanoiCert.edgeOK 7 dist7) 512 (512 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 512) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_5 : Holds (HanoiCert.edgeOK 7 dist7) 640 (640 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 640) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_6 : Holds (HanoiCert.edgeOK 7 dist7) 768 (768 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 768) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_7 : Holds (HanoiCert.edgeOK 7 dist7) 896 (896 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 896) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_8 : Holds (HanoiCert.edgeOK 7 dist7) 1024 (1024 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 1024) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_9 : Holds (HanoiCert.edgeOK 7 dist7) 1152 (1152 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 1152) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_10 : Holds (HanoiCert.edgeOK 7 dist7) 1280 (1280 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 1280) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_11 : Holds (HanoiCert.edgeOK 7 dist7) 1408 (1408 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 1408) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_12 : Holds (HanoiCert.edgeOK 7 dist7) 1536 (1536 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 1536) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_13 : Holds (HanoiCert.edgeOK 7 dist7) 1664 (1664 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 1664) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_14 : Holds (HanoiCert.edgeOK 7 dist7) 1792 (1792 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 1792) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_15 : Holds (HanoiCert.edgeOK 7 dist7) 1920 (1920 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 1920) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_16 : Holds (HanoiCert.edgeOK 7 dist7) 2048 (2048 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 2048) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_17 : Holds (HanoiCert.edgeOK 7 dist7) 2176 (2176 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 2176) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_18 : Holds (HanoiCert.edgeOK 7 dist7) 2304 (2304 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 2304) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_19 : Holds (HanoiCert.edgeOK 7 dist7) 2432 (2432 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 2432) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_20 : Holds (HanoiCert.edgeOK 7 dist7) 2560 (2560 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 2560) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_21 : Holds (HanoiCert.edgeOK 7 dist7) 2688 (2688 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 2688) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_22 : Holds (HanoiCert.edgeOK 7 dist7) 2816 (2816 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 2816) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_23 : Holds (HanoiCert.edgeOK 7 dist7) 2944 (2944 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 2944) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_24 : Holds (HanoiCert.edgeOK 7 dist7) 3072 (3072 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 3072) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_25 : Holds (HanoiCert.edgeOK 7 dist7) 3200 (3200 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 3200) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_26 : Holds (HanoiCert.edgeOK 7 dist7) 3328 (3328 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 3328) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_27 : Holds (HanoiCert.edgeOK 7 dist7) 3456 (3456 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 3456) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_28 : Holds (HanoiCert.edgeOK 7 dist7) 3584 (3584 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 3584) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_29 : Holds (HanoiCert.edgeOK 7 dist7) 3712 (3712 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 3712) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_30 : Holds (HanoiCert.edgeOK 7 dist7) 3840 (3840 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 3840) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_31 : Holds (HanoiCert.edgeOK 7 dist7) 3968 (3968 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 3968) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_32 : Holds (HanoiCert.edgeOK 7 dist7) 4096 (4096 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 4096) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_33 : Holds (HanoiCert.edgeOK 7 dist7) 4224 (4224 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 4224) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_34 : Holds (HanoiCert.edgeOK 7 dist7) 4352 (4352 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 4352) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_35 : Holds (HanoiCert.edgeOK 7 dist7) 4480 (4480 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 4480) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_36 : Holds (HanoiCert.edgeOK 7 dist7) 4608 (4608 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 4608) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_37 : Holds (HanoiCert.edgeOK 7 dist7) 4736 (4736 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 4736) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_38 : Holds (HanoiCert.edgeOK 7 dist7) 4864 (4864 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 4864) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_39 : Holds (HanoiCert.edgeOK 7 dist7) 4992 (4992 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 4992) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_40 : Holds (HanoiCert.edgeOK 7 dist7) 5120 (5120 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 5120) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_41 : Holds (HanoiCert.edgeOK 7 dist7) 5248 (5248 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 5248) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_42 : Holds (HanoiCert.edgeOK 7 dist7) 5376 (5376 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 5376) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_43 : Holds (HanoiCert.edgeOK 7 dist7) 5504 (5504 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 5504) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_44 : Holds (HanoiCert.edgeOK 7 dist7) 5632 (5632 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 5632) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_45 : Holds (HanoiCert.edgeOK 7 dist7) 5760 (5760 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 5760) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_46 : Holds (HanoiCert.edgeOK 7 dist7) 5888 (5888 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 5888) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_47 : Holds (HanoiCert.edgeOK 7 dist7) 6016 (6016 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 6016) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_48 : Holds (HanoiCert.edgeOK 7 dist7) 6144 (6144 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 6144) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_49 : Holds (HanoiCert.edgeOK 7 dist7) 6272 (6272 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 6272) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_50 : Holds (HanoiCert.edgeOK 7 dist7) 6400 (6400 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 6400) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_51 : Holds (HanoiCert.edgeOK 7 dist7) 6528 (6528 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 6528) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_52 : Holds (HanoiCert.edgeOK 7 dist7) 6656 (6656 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 6656) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_53 : Holds (HanoiCert.edgeOK 7 dist7) 6784 (6784 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 6784) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_54 : Holds (HanoiCert.edgeOK 7 dist7) 6912 (6912 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 6912) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_55 : Holds (HanoiCert.edgeOK 7 dist7) 7040 (7040 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 7040) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_56 : Holds (HanoiCert.edgeOK 7 dist7) 7168 (7168 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 7168) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_57 : Holds (HanoiCert.edgeOK 7 dist7) 7296 (7296 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 7296) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_58 : Holds (HanoiCert.edgeOK 7 dist7) 7424 (7424 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 7424) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_59 : Holds (HanoiCert.edgeOK 7 dist7) 7552 (7552 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 7552) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_60 : Holds (HanoiCert.edgeOK 7 dist7) 7680 (7680 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 7680) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_61 : Holds (HanoiCert.edgeOK 7 dist7) 7808 (7808 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 7808) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_62 : Holds (HanoiCert.edgeOK 7 dist7) 7936 (7936 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 7936) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_63 : Holds (HanoiCert.edgeOK 7 dist7) 8064 (8064 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 8064) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_64 : Holds (HanoiCert.edgeOK 7 dist7) 8192 (8192 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 8192) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_65 : Holds (HanoiCert.edgeOK 7 dist7) 8320 (8320 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 8320) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_66 : Holds (HanoiCert.edgeOK 7 dist7) 8448 (8448 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 8448) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_67 : Holds (HanoiCert.edgeOK 7 dist7) 8576 (8576 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 8576) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_68 : Holds (HanoiCert.edgeOK 7 dist7) 8704 (8704 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 8704) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_69 : Holds (HanoiCert.edgeOK 7 dist7) 8832 (8832 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 8832) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_70 : Holds (HanoiCert.edgeOK 7 dist7) 8960 (8960 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 8960) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_71 : Holds (HanoiCert.edgeOK 7 dist7) 9088 (9088 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 9088) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_72 : Holds (HanoiCert.edgeOK 7 dist7) 9216 (9216 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 9216) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_73 : Holds (HanoiCert.edgeOK 7 dist7) 9344 (9344 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 9344) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_74 : Holds (HanoiCert.edgeOK 7 dist7) 9472 (9472 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 9472) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_75 : Holds (HanoiCert.edgeOK 7 dist7) 9600 (9600 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 9600) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_76 : Holds (HanoiCert.edgeOK 7 dist7) 9728 (9728 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 9728) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_77 : Holds (HanoiCert.edgeOK 7 dist7) 9856 (9856 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 9856) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_78 : Holds (HanoiCert.edgeOK 7 dist7) 9984 (9984 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 9984) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_79 : Holds (HanoiCert.edgeOK 7 dist7) 10112 (10112 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 10112) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_80 : Holds (HanoiCert.edgeOK 7 dist7) 10240 (10240 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 10240) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_81 : Holds (HanoiCert.edgeOK 7 dist7) 10368 (10368 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 10368) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_82 : Holds (HanoiCert.edgeOK 7 dist7) 10496 (10496 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 10496) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_83 : Holds (HanoiCert.edgeOK 7 dist7) 10624 (10624 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 10624) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_84 : Holds (HanoiCert.edgeOK 7 dist7) 10752 (10752 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 10752) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_85 : Holds (HanoiCert.edgeOK 7 dist7) 10880 (10880 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 10880) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_86 : Holds (HanoiCert.edgeOK 7 dist7) 11008 (11008 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 11008) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_87 : Holds (HanoiCert.edgeOK 7 dist7) 11136 (11136 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 11136) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_88 : Holds (HanoiCert.edgeOK 7 dist7) 11264 (11264 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 11264) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_89 : Holds (HanoiCert.edgeOK 7 dist7) 11392 (11392 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 11392) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_90 : Holds (HanoiCert.edgeOK 7 dist7) 11520 (11520 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 11520) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_91 : Holds (HanoiCert.edgeOK 7 dist7) 11648 (11648 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 11648) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_92 : Holds (HanoiCert.edgeOK 7 dist7) 11776 (11776 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 11776) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_93 : Holds (HanoiCert.edgeOK 7 dist7) 11904 (11904 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 11904) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_94 : Holds (HanoiCert.edgeOK 7 dist7) 12032 (12032 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 12032) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_95 : Holds (HanoiCert.edgeOK 7 dist7) 12160 (12160 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 12160) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_96 : Holds (HanoiCert.edgeOK 7 dist7) 12288 (12288 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 12288) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_97 : Holds (HanoiCert.edgeOK 7 dist7) 12416 (12416 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 12416) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_98 : Holds (HanoiCert.edgeOK 7 dist7) 12544 (12544 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 12544) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_99 : Holds (HanoiCert.edgeOK 7 dist7) 12672 (12672 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 12672) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_100 : Holds (HanoiCert.edgeOK 7 dist7) 12800 (12800 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 12800) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_101 : Holds (HanoiCert.edgeOK 7 dist7) 12928 (12928 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 12928) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_102 : Holds (HanoiCert.edgeOK 7 dist7) 13056 (13056 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 13056) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_103 : Holds (HanoiCert.edgeOK 7 dist7) 13184 (13184 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 13184) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_104 : Holds (HanoiCert.edgeOK 7 dist7) 13312 (13312 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 13312) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_105 : Holds (HanoiCert.edgeOK 7 dist7) 13440 (13440 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 13440) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_106 : Holds (HanoiCert.edgeOK 7 dist7) 13568 (13568 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 13568) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_107 : Holds (HanoiCert.edgeOK 7 dist7) 13696 (13696 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 13696) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_108 : Holds (HanoiCert.edgeOK 7 dist7) 13824 (13824 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 13824) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_109 : Holds (HanoiCert.edgeOK 7 dist7) 13952 (13952 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 13952) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_110 : Holds (HanoiCert.edgeOK 7 dist7) 14080 (14080 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 14080) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_111 : Holds (HanoiCert.edgeOK 7 dist7) 14208 (14208 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 14208) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_112 : Holds (HanoiCert.edgeOK 7 dist7) 14336 (14336 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 14336) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_113 : Holds (HanoiCert.edgeOK 7 dist7) 14464 (14464 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 14464) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_114 : Holds (HanoiCert.edgeOK 7 dist7) 14592 (14592 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 14592) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_115 : Holds (HanoiCert.edgeOK 7 dist7) 14720 (14720 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 14720) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_116 : Holds (HanoiCert.edgeOK 7 dist7) 14848 (14848 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 14848) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_117 : Holds (HanoiCert.edgeOK 7 dist7) 14976 (14976 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 14976) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_118 : Holds (HanoiCert.edgeOK 7 dist7) 15104 (15104 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 15104) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_119 : Holds (HanoiCert.edgeOK 7 dist7) 15232 (15232 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 15232) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_120 : Holds (HanoiCert.edgeOK 7 dist7) 15360 (15360 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 15360) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_121 : Holds (HanoiCert.edgeOK 7 dist7) 15488 (15488 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 15488) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_122 : Holds (HanoiCert.edgeOK 7 dist7) 15616 (15616 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 15616) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_123 : Holds (HanoiCert.edgeOK 7 dist7) 15744 (15744 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 15744) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_124 : Holds (HanoiCert.edgeOK 7 dist7) 15872 (15872 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 15872) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_125 : Holds (HanoiCert.edgeOK 7 dist7) 16000 (16000 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 16000) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_126 : Holds (HanoiCert.edgeOK 7 dist7) 16128 (16128 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 16128) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7_127 : Holds (HanoiCert.edgeOK 7 dist7) 16256 (16256 + 128) :=
  of_run (p := (HanoiCert.edgeOK 7 dist7)) (s := 16256) (m := 128) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem check7 : ∀ x < 4^7, HanoiCert.edgeOK 7 dist7 x = true := by
  have table : Holds (HanoiCert.edgeOK 7 dist7) 0 16384 := (glue (m := 8192) (glue (m := 4096) (glue (m := 2048) (glue (m := 1024) (glue (m := 512) (glue (m := 256) (glue (m := 128) c7_0 c7_1) (glue (m := 384) c7_2 c7_3)) (glue (m := 768) (glue (m := 640) c7_4 c7_5) (glue (m := 896) c7_6 c7_7))) (glue (m := 1536) (glue (m := 1280) (glue (m := 1152) c7_8 c7_9) (glue (m := 1408) c7_10 c7_11)) (glue (m := 1792) (glue (m := 1664) c7_12 c7_13) (glue (m := 1920) c7_14 c7_15)))) (glue (m := 3072) (glue (m := 2560) (glue (m := 2304) (glue (m := 2176) c7_16 c7_17) (glue (m := 2432) c7_18 c7_19)) (glue (m := 2816) (glue (m := 2688) c7_20 c7_21) (glue (m := 2944) c7_22 c7_23))) (glue (m := 3584) (glue (m := 3328) (glue (m := 3200) c7_24 c7_25) (glue (m := 3456) c7_26 c7_27)) (glue (m := 3840) (glue (m := 3712) c7_28 c7_29) (glue (m := 3968) c7_30 c7_31))))) (glue (m := 6144) (glue (m := 5120) (glue (m := 4608) (glue (m := 4352) (glue (m := 4224) c7_32 c7_33) (glue (m := 4480) c7_34 c7_35)) (glue (m := 4864) (glue (m := 4736) c7_36 c7_37) (glue (m := 4992) c7_38 c7_39))) (glue (m := 5632) (glue (m := 5376) (glue (m := 5248) c7_40 c7_41) (glue (m := 5504) c7_42 c7_43)) (glue (m := 5888) (glue (m := 5760) c7_44 c7_45) (glue (m := 6016) c7_46 c7_47)))) (glue (m := 7168) (glue (m := 6656) (glue (m := 6400) (glue (m := 6272) c7_48 c7_49) (glue (m := 6528) c7_50 c7_51)) (glue (m := 6912) (glue (m := 6784) c7_52 c7_53) (glue (m := 7040) c7_54 c7_55))) (glue (m := 7680) (glue (m := 7424) (glue (m := 7296) c7_56 c7_57) (glue (m := 7552) c7_58 c7_59)) (glue (m := 7936) (glue (m := 7808) c7_60 c7_61) (glue (m := 8064) c7_62 c7_63)))))) (glue (m := 12288) (glue (m := 10240) (glue (m := 9216) (glue (m := 8704) (glue (m := 8448) (glue (m := 8320) c7_64 c7_65) (glue (m := 8576) c7_66 c7_67)) (glue (m := 8960) (glue (m := 8832) c7_68 c7_69) (glue (m := 9088) c7_70 c7_71))) (glue (m := 9728) (glue (m := 9472) (glue (m := 9344) c7_72 c7_73) (glue (m := 9600) c7_74 c7_75)) (glue (m := 9984) (glue (m := 9856) c7_76 c7_77) (glue (m := 10112) c7_78 c7_79)))) (glue (m := 11264) (glue (m := 10752) (glue (m := 10496) (glue (m := 10368) c7_80 c7_81) (glue (m := 10624) c7_82 c7_83)) (glue (m := 11008) (glue (m := 10880) c7_84 c7_85) (glue (m := 11136) c7_86 c7_87))) (glue (m := 11776) (glue (m := 11520) (glue (m := 11392) c7_88 c7_89) (glue (m := 11648) c7_90 c7_91)) (glue (m := 12032) (glue (m := 11904) c7_92 c7_93) (glue (m := 12160) c7_94 c7_95))))) (glue (m := 14336) (glue (m := 13312) (glue (m := 12800) (glue (m := 12544) (glue (m := 12416) c7_96 c7_97) (glue (m := 12672) c7_98 c7_99)) (glue (m := 13056) (glue (m := 12928) c7_100 c7_101) (glue (m := 13184) c7_102 c7_103))) (glue (m := 13824) (glue (m := 13568) (glue (m := 13440) c7_104 c7_105) (glue (m := 13696) c7_106 c7_107)) (glue (m := 14080) (glue (m := 13952) c7_108 c7_109) (glue (m := 14208) c7_110 c7_111)))) (glue (m := 15360) (glue (m := 14848) (glue (m := 14592) (glue (m := 14464) c7_112 c7_113) (glue (m := 14720) c7_114 c7_115)) (glue (m := 15104) (glue (m := 14976) c7_116 c7_117) (glue (m := 15232) c7_118 c7_119))) (glue (m := 15872) (glue (m := 15616) (glue (m := 15488) c7_120 c7_121) (glue (m := 15744) c7_122 c7_123)) (glue (m := 16128) (glue (m := 16000) c7_124 c7_125) (glue (m := 16256) c7_126 c7_127)))))))
  intro x hx
  exact table x (Nat.zero_le _) hx

end HanoiData

namespace HanoiData
open HanoiCert OMA.S_oeis_a338024

private def smallDist0 (x : ℕ) : ℕ := (0x0 >>> (8*x)) % 256
private def smallPath0 : List (ℕ × ℕ) := []
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem value0_1 : OMA.S_oeis_a338024.a 0 = 0 := by
  have edge : Holds (edgeOK 0 smallDist0) 0 (0+1) := of_run (by decide +kernel)
  have up := replay_sound 0 smallPath0 (by decide +kernel : replay 0 1 0 smallPath0 = true)
  rw [zero_decode] at up
  exact exact_one up (lower_bound smallDist0 (fun x hx => edge x (Nat.zero_le _) hx)
    (by decide +kernel) (by decide +kernel))

private def smallDist1 (x : ℕ) : ℕ := (0x3020100 >>> (8*x)) % 256
private def smallPath1 : List (ℕ × ℕ) := [(0,1)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem value1_1 : OMA.S_oeis_a338024.a 1 = 1 := by
  have edge : Holds (edgeOK 1 smallDist1) 0 (0+4) := of_run (by decide +kernel)
  have up := replay_sound 0 smallPath1 (by decide +kernel : replay 1 1 0 smallPath1 = true)
  rw [zero_decode] at up
  exact exact_one up (lower_bound smallDist1 (fun x hx => edge x (Nat.zero_le _) hx)
    (by decide +kernel) (by decide +kernel))

private def smallDist2 (x : ℕ) : ℕ := (0xa090807050807060403060503020100 >>> (8*x)) % 256
private def smallPath2 : List (ℕ × ℕ) := [(0,1), (0,2), (1,6), (0,7), (0,4), (0,5)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem value2_1 : OMA.S_oeis_a338024.a 2 = 6 := by
  have edge : Holds (edgeOK 2 smallDist2) 0 (0+16) := of_run (by decide +kernel)
  have up := replay_sound 0 smallPath2 (by decide +kernel : replay 2 1 0 smallPath2 = true)
  rw [zero_decode] at up
  exact exact_one up (lower_bound smallDist2 (fun x hx => edge x (Nat.zero_le _) hx)
    (by decide +kernel) (by decide +kernel))

private def smallDist3 (x : ℕ) : ℕ := (0x15141312101312110f0e11100e0d0c0f0c0b0a090f1211100e0d100f0d0c0b0e0b0a0908060908070d0c0f0e0c0b0a0d0a090807050807060403060503020100 >>> (8*x)) % 256
private def smallPath3 : List (ℕ × ℕ) := [(0,1), (0,2), (1,6), (0,7), (1,11), (2,27), (0,24), (0,25), (1,29), (0,30), (1,18), (1,22), (0,23), (0,20), (0,21)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem value3_1 : OMA.S_oeis_a338024.a 3 = 15 := by
  have edge : Holds (edgeOK 3 smallDist3) 0 (0+64) := of_run (by decide +kernel)
  have up := replay_sound 0 smallPath3 (by decide +kernel : replay 3 1 0 smallPath3 = true)
  rw [zero_decode] at up
  exact exact_one up (lower_bound smallDist3 (fun x hx => edge x (Nat.zero_le _) hx)
    (by decide +kernel) (by decide +kernel))

private def smallDist4 (x : ℕ) : ℕ := (0x282726252726252426252423252423221f2221202225242321242322202322211e1d201f1d1c1f1e201f22211f1e1d201d1c1b1a1c1b1a191b1a19181e1d1c1b171615141619181715141716141312111a1d1c1b21242322201f22211f1e1d20191c1b1a181b1a191f1e21201e1d1c1f181b1a19171a191816151817191c1b1a161514131114131214131211131211100d0c0f0e101312110f0e11100e0d100f18171a19171619181a191c1b19181b1a1716151816151417151413161817161915141312101312110f0e11100e0d0c0f0c0b0a090f1211100e0d100f0d0c0b0e0b0a0908060908070d0c0f0e0c0b0a0d0a090807050807060403060503020100 >>> (8*x)) % 256
private def smallPath4 : List (ℕ × ℕ) := [(0,1), (0,2), (1,6), (0,7), (1,11), (2,27), (0,24), (1,28), (2,44), (0,45), (0,46), (3,110), (1,98), (1,102), (0,103), (0,100), (2,116), (1,120), (0,121), (2,73), (1,77), (0,78), (2,94), (1,82), (1,86), (0,87), (0,84), (0,85)]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem value4_1 : OMA.S_oeis_a338024.a 4 = 28 := by
  have edge : Holds (edgeOK 4 smallDist4) 0 (0+256) := of_run (by decide +kernel)
  have up := replay_sound 0 smallPath4 (by decide +kernel : replay 4 1 0 smallPath4 = true)
  rw [zero_decode] at up
  exact exact_one up (lower_bound smallDist4 (fun x hx => edge x (Nat.zero_le _) hx)
    (by decide +kernel) (by decide +kernel))

end HanoiData

namespace HanoiData
open HanoiCert

theorem value5_1 : OMA.S_oeis_a338024.a 5 = 57 :=
  exact_one upper5_1 (lower_bound dist5 check5 (by decide +kernel) (by decide +kernel))

theorem value6_1 : OMA.S_oeis_a338024.a 6 = 98 :=
  exact_one upper6_1 (lower_bound dist6 check6 (by decide +kernel) (by decide +kernel))

theorem value7_1 : OMA.S_oeis_a338024.a 7 = 179 :=
  exact_one upper7_1 (lower_bound dist7 check7 (by decide +kernel) (by decide +kernel))

end HanoiData

end A338024Initial

theorem OMA.solution : OMA.R_oeis_a338024_R1.H1 := by
  intro n hn
  interval_cases n
  · rw [A338024Initial.HanoiData.value0_1]
    decide
  · rw [A338024Initial.HanoiData.value1_1]
    decide
  · rw [A338024Initial.HanoiData.value2_1]
    decide
  · rw [A338024Initial.HanoiData.value3_1]
    decide
  · rw [A338024Initial.HanoiData.value4_1]
    decide
  · rw [A338024Initial.HanoiData.value5_1]
    decide
  · rw [A338024Initial.HanoiData.value6_1]
    decide
  · rw [A338024Initial.HanoiData.value7_1]
    decide
