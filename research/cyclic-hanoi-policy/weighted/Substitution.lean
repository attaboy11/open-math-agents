import OMAStatements.S_oeis_a338024

/-! Replace the smallest disk of a cyclic four-peg Hanoi path by a tower. -/
namespace HanoiSubstitution

open OMA.S_oeis_a338024

abbrev Config (n : ℕ) := Fin n → Fin 4

/-- Paths use exactly the legal moves in the registered one-peg-away problem. -/
def Walk {n : ℕ} : ℕ → Config n → Config n → Prop
  | 0, s, t => s = t
  | k+1, s, t => ∃ u, Step s u ∧ Walk k u t

theorem walk_iff_trace {n k : ℕ} {s t : Config n} : Walk k s t ↔
    ∃ f : Fin (k+1) → Config n, f 0 = s ∧ f (Fin.last k) = t ∧
      ∀ i : Fin k, Step (f i.castSucc) (f i.succ) := by
  induction k generalizing s with
  | zero =>
    constructor
    · intro eq; exact ⟨fun _ => s,rfl,eq,Fin.elim0⟩
    · rintro ⟨f,h0,hl,_⟩; exact h0.symm.trans hl
  | succ k ih =>
    constructor
    · rintro ⟨u,hu,ht⟩
      obtain ⟨f,f0,fl,fs⟩ := ih.mp ht
      refine ⟨Fin.cons s f,by simp,by simpa [← Fin.succ_last] using fl,?_⟩
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa [f0] using hu
      · simpa [← Fin.succ_castSucc] using fs j
    · rintro ⟨f,f0,fl,fs⟩
      refine ⟨f 1,?_,ih.mpr ⟨fun i => f i.succ,rfl,?_,?_⟩⟩
      · simpa [f0] using fs 0
      · simpa [Fin.succ_last] using fl
      · intro j; exact fs j.succ

private theorem join {n a b : ℕ} {s u t : Config n} (h : Walk a s u) (g : Walk b u t) :
    Walk (a+b) s t := by
  induction a generalizing s with
  | zero => change s = u at h; simpa [h] using g
  | succ a ih =>
    obtain ⟨v,hv,vr⟩ := h
    rw [Nat.succ_add]
    exact ⟨v,hv,ih vr⟩

private theorem mapWalk {n m k : ℕ} (φ : Config n → Config m)
    (mapStep : ∀ {s t}, Step s t → Step (φ s) (φ t)) {s t : Config n} (h : Walk k s t) :
    Walk k (φ s) (φ t) := by
  induction k generalizing s with
  | zero => exact congrArg φ h
  | succ k ih =>
    obtain ⟨u,hu,ut⟩ := h
    exact ⟨φ u,mapStep hu,ih ut⟩

private def rotate {n : ℕ} (p : Fin 4) (s : Config n) : Config n :=
  fun d => p + s d

private theorem rotate_step {n : ℕ} (p : Fin 4) {s t : Config n} (h : Step s t) :
    Step (rotate p s) (rotate p t) := by
  obtain ⟨d,leg,rfl⟩ := h
  refine ⟨d,fun e he => ?_,?_⟩
  · simpa [rotate, add_assoc] using leg e he
  · funext j
    by_cases hj : j = d
    · subst j; simp [rotate, add_assoc]
    · simp [rotate, Function.update_of_ne hj]

private def splice {k n : ℕ} (lo : Config k) (hi : Config n) : Config (k+n) :=
  Fin.addCases lo hi

private theorem cross_lt {k n : ℕ} (i : Fin k) (j : Fin n) :
    i.castAdd n < j.natAdd k := by
  change i.val < k+j.val
  omega

private theorem low_step {k n : ℕ} {s t : Config k} (hi : Config n) (h : Step s t) :
    Step (splice s hi) (splice t hi) := by
  obtain ⟨d,leg,rfl⟩ := h
  refine ⟨d.castAdd n,?_,?_⟩
  · intro e
    induction e using Fin.addCases with
    | left e => intro he; simpa [splice] using leg e he
    | right e => intro he; exact (not_lt_of_ge (cross_lt d e).le he).elim
  · funext j
    induction j using Fin.addCases with
    | left j =>
      by_cases hj : j = d
      · subst j; simp [splice]
      · have ne : j.castAdd n ≠ d.castAdd n := fun h => hj (Fin.ext (congrArg (fun z : Fin (k+n) => z.val) h))
        simp [splice, Function.update_of_ne hj, Function.update_of_ne ne]
    | right j =>
      simp [splice, Function.update_of_ne (ne_of_gt (cross_lt d j))]

/-- Stacked copies of template disk 0 occupy the first k places in size order. -/
def expand (k : ℕ) {n : ℕ} (s : Config (n+1)) : Config (k+n) :=
  splice (fun _ => s 0) (fun j => s j.succ)

private theorem high_step {n k : ℕ} (s : Config (n+1)) (d : Fin n)
    (leg : Legal s d.succ) :
    Step (expand k s) (expand k (Function.update s d.succ (s d.succ + 1))) := by
  refine ⟨d.natAdd k,?_,?_⟩
  · intro e
    induction e using Fin.addCases with
    | left e => intro _; simpa [expand,splice] using leg 0 (Fin.succ_pos d)
    | right e =>
      intro he
      have he' : e < d := by
        change k + e.val < k + d.val at he
        exact Nat.lt_of_add_lt_add_left he
      simpa [expand,splice] using leg e.succ (Fin.succ_lt_succ_iff.mpr he')
  · funext j
    induction j using Fin.addCases with
    | left j =>
      simp [expand,splice, Function.update_of_ne (ne_of_lt (Fin.succ_pos d)),
        Function.update_of_ne (ne_of_lt (cross_lt j d))]
    | right j =>
      by_cases hj : j = d
      · subst j; simp [expand,splice]
      · have a : j.succ ≠ d.succ := fun eq => hj (Fin.succ_inj.mp eq)
        have b : j.natAdd k ≠ d.natAdd k := by simpa using hj
        simp [expand,splice,Function.update_of_ne a,Function.update_of_ne b]

private theorem tower_move {n k L : ℕ} (s : Config (n+1)) (small : Solvable k L) :
    Walk L (expand k s) (expand k (Function.update s 0 (s 0 + 1))) := by
  have base : Walk L (fun _ : Fin k => 0) (fun _ => 1) := walk_iff_trace.mpr small
  have turn := mapWalk (rotate (s 0)) (rotate_step (s 0)) base
  have up := mapWalk (fun a => splice a (fun j : Fin n => s j.succ)) (low_step _) turn
  have left : rotate (s 0) (fun _ : Fin k => 0) = fun _ => s 0 := by funext _; simp [rotate]
  have right : rotate (s 0) (fun _ : Fin k => 1) = fun _ => s 0 + 1 := rfl
  rw [left,right] at up
  simpa [expand,Function.update_of_ne (Fin.succ_ne_zero _)] using up

/-- A template labels each actual native move by its moved disk. The two indices
count moves of the smallest disk and all remaining disks respectively. -/
inductive Counted {n : ℕ} : ℕ → ℕ → Config (n+1) → Config (n+1) → Prop
  | nil (s) : Counted 0 0 s s
  | smallest {c b s t} :
      Counted c b (Function.update s 0 (s 0 + 1)) t → Counted (c+1) b s t
  | larger {c b s t} (d : Fin n) (legal : Legal s d.succ) :
      Counted c b (Function.update s d.succ (s d.succ + 1)) t → Counted c (b+1) s t

theorem lift_counted {n k L c b : ℕ} {s t : Config (n+1)} (small : Solvable k L)
    (h : Counted c b s t) : Walk (c * L + b) (expand k s) (expand k t) := by
  induction h with
  | nil s => simp [Walk]
  | @smallest c b s t _ ih =>
    have together := join (tower_move s small) ih
    simpa only [Nat.succ_mul, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using together
  | @larger c b s t d legal _ ih =>
    exact ⟨_, high_step s d legal, ih⟩

/-- Inspect the distinguished disk at successive times in this particular trace. -/
def counts {n : ℕ} : (m : ℕ) → (Fin (m+1) → Config (n+1)) → ℕ × ℕ
  | 0, _ => (0,0)
  | m+1, f =>
    let rest := counts m (fun i => f i.succ)
    if f 0 0 = f 1 0 then (rest.1, rest.2+1) else (rest.1+1, rest.2)

theorem counts_total {n m : ℕ} (f : Fin (m+1) → Config (n+1)) :
    (counts m f).1 + (counts m f).2 = m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have ht := ih (fun i => f i.succ)
    simp only [counts]
    split <;> simp only <;> omega

theorem counted_of_trace {n m : ℕ} (f : Fin (m+1) → Config (n+1))
    (steps : ∀ i : Fin m, Step (f i.castSucc) (f i.succ)) :
    Counted (counts m f).1 (counts m f).2 (f 0) (f (Fin.last m)) := by
  induction m with
  | zero => exact Counted.nil _
  | succ m ih =>
    have tail := ih (fun i => f i.succ) (fun j => steps j.succ)
    rw [Fin.succ_last] at tail
    obtain ⟨d,leg,eqn⟩ := steps 0
    change f 1 = Function.update (f 0) d (f 0 d + 1) at eqn
    change Legal (f 0) d at leg
    induction d using Fin.cases with
    | zero =>
      have moved : f 0 0 ≠ f 1 0 := by
        rw [eqn, Function.update_self]
        intro h
        simp at h
      simp only [counts, if_neg moved]
      apply Counted.smallest
      rw [← eqn]
      exact tail
    | succ d =>
      have fixed : f 0 0 = f 1 0 := by rw [eqn,Function.update_of_ne (ne_of_lt (Fin.succ_pos d))]
      simp only [counts, if_pos fixed]
      apply Counted.larger d leg
      rw [← eqn]
      exact tail

private theorem expand_const {k n : ℕ} (p : Fin 4) :
    expand k (fun _ : Fin (n+1) => p) = fun _ => p := by
  funext j
  induction j using Fin.addCases <;> simp [expand,splice]

/-- Replace the smallest disk in any particular native adjacent-transfer trace.
The functions examined by counts are the very functions required in Solvable. -/
theorem substitute {n k m L : ℕ} (small : Solvable k L)
    (f : Fin (m+1) → Config (n+1)) (start : f 0 = fun _ => 0)
    (finish : f (Fin.last m) = fun _ => 1)
    (steps : ∀ i : Fin m, Step (f i.castSucc) (f i.succ)) :
    Solvable (n+k) ((counts m f).1 * L + (counts m f).2) := by
  have lifted := lift_counted small (counted_of_trace f steps)
  rw [start, finish, expand_const, expand_const] at lifted
  rw [Nat.add_comm n k]
  exact walk_iff_trace.mp lifted

/-- A counted template with c smallest moves and b other moves gives the same
native transfer bound without first choosing a particular time indexing. -/
theorem substitute_counted {n k L c b : ℕ} (small : Solvable k L)
    (template : Counted c b (fun _ : Fin (n+1) => 0) (fun _ => 1)) :
    Solvable (n+k) (c * L + b) := by
  have lifted := lift_counted small template
  rw [expand_const, expand_const] at lifted
  rw [Nat.add_comm n k]
  exact walk_iff_trace.mp lifted

theorem distance_le {n k L c b : ℕ} (small : Solvable k L)
    (template : Counted c b (fun _ : Fin (n+1) => 0) (fun _ => 1)) :
    a (n+k) ≤ c * L + b :=
  Nat.sInf_le (s := {j | Solvable (n+k) j}) (substitute_counted small template)

/-- Two one-step moves take the small disk to peg 2. The large disk can
then move. Three more small moves take it clockwise from 2 to 1. -/
private theorem two_disk : Counted (n := 1) 5 1 (fun _ => 0) (fun _ => 1) := by
  apply Counted.smallest
  apply Counted.smallest
  apply Counted.larger 0
  · unfold Legal
    decide
  apply Counted.smallest
  apply Counted.smallest
  apply Counted.smallest
  convert Counted.nil _ using 1
  decide

theorem shortest (n : ℕ) : Solvable n (a n) := by
  have path_exists : ∀ k : ℕ, ∃ L, Solvable k L := by
    intro k
    induction k with
    | zero =>
      refine ⟨0, walk_iff_trace.mp ?_⟩
      change (fun _ : Fin 0 => (0 : Fin 4)) = fun _ => 1
      funext i
      exact Fin.elim0 i
    | succ k ih =>
      obtain ⟨L,hL⟩ := ih
      exact ⟨_,by simpa [Nat.add_comm] using substitute_counted hL two_disk⟩
  exact Nat.sInf_mem (s := {j | Solvable n j}) (path_exists n)

theorem distance_le_shortest {n k c b : ℕ}
    (template : Counted c b (fun _ : Fin (n+1) => 0) (fun _ => 1)) :
    a (n+k) ≤ c * a k + b := distance_le (shortest k) template

#print axioms substitute
#print axioms distance_le_shortest
#print axioms distance_le

end HanoiSubstitution
