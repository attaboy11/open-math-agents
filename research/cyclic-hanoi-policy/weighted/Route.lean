import Substitution

/-! A reflected checker for blocks of explicit cyclic Hanoi moves. -/
namespace HanoiSubstitution.Route

open OMA.S_oeis_a338024

/-- Disk zero occupies the least-significant base-four digit. -/
def decode (n x : ℕ) (d : Fin n) : Fin 4 := Fin.ofNat 4 (x / 4^d.val)

def advance (x d : ℕ) : ℕ :=
  let weight := 4^d
  if x / weight % 4 = 3 then x - 3 * weight else x + weight

/-- The checker tests the registered legality predicate and verifies the new
code against the registered function update at every disk. -/
def valid (n x d y : ℕ) : Bool :=
  if hd : d < n then
    let i : Fin n := ⟨d,hd⟩
    decide ((∀ j : Fin n, j < i → decode n x j ≠ decode n x i ∧
          decode n x j ≠ decode n x i + 1) ∧
      decode n y = Function.update (decode n x) i (decode n x i + 1))
  else false

def result (n x : ℕ) : List ℕ → Option (ℕ × ℕ × ℕ)
  | [] => some (x,0,0)
  | d :: rest =>
    let y := advance x d
    if valid n x d y then
      (result n y rest).map fun (z,c,b) => if d = 0 then (z,c+1,b) else (z,c,b+1)
    else none

/-- The input n counts the disks larger than the distinguished smallest disk.
The supplied codes identify a chunk's two endpoints. -/
def check (n start stop c b : ℕ) (moves : List ℕ) : Bool :=
  result (n+1) start moves == some (stop,c,b)

private theorem prepend {n x d y c b : ℕ} {t : Config (n+1)}
    (ok : valid (n+1) x d y = true) (h : Counted c b (decode (n+1) y) t) :
    Counted (if d=0 then c+1 else c) (if d=0 then b else b+1) (decode (n+1) x) t := by
  unfold valid at ok
  split at ok
  next hd =>
    obtain ⟨legal,updated⟩ := of_decide_eq_true ok
    rw [updated] at h
    rcases d with _ | d
    · exact Counted.smallest h
    · simp only [Nat.succ_ne_zero, if_false]
      let i : Fin n := ⟨d,by omega⟩
      exact Counted.larger i legal h
  next => contradiction

private theorem result_sound {n x z c b : ℕ} (moves : List ℕ)
    (h : result (n+1) x moves = some (z,c,b)) :
    Counted c b (decode (n+1) x) (decode (n+1) z) := by
  induction moves generalizing x z c b with
  | nil =>
    simp [result] at h
    obtain ⟨rfl,rfl,rfl⟩ := h
    exact Counted.nil _
  | cons d rest ih =>
    by_cases ok : valid (n+1) x d (advance x d) = true
    · cases hr : result (n+1) (advance x d) rest with
      | none => simp [result,ok,hr] at h
      | some r =>
        obtain ⟨u,v,w⟩ := r
        have step := prepend ok (ih hr)
        by_cases hd : d = 0
        · subst d
          simp [result,ok,hr] at h
          obtain ⟨rfl,rfl,rfl⟩ := h
          simpa using step
        · simp [result,ok,hr,hd] at h
          obtain ⟨rfl,rfl,rfl⟩ := h
          simpa [hd] using step
    · simp [result,ok] at h

theorem chunk_sound {n start stop c b : ℕ} {moves : List ℕ}
    (checked : check n start stop c b moves = true) :
    Counted c b (decode (n+1) start) (decode (n+1) stop) :=
  result_sound moves (eq_of_beq checked)

/-- Combine checked chunks at their common configuration. A balanced tree of
applications keeps the depth logarithmic for long routes. -/
theorem combine {n a b c d : ℕ} {s t u : Config (n+1)}
    (first : Counted a b s t) (second : Counted c d t u) :
    Counted (a+c) (b+d) s u := by
  induction first with
  | nil s => simpa using second
  | smallest _ ih => simpa [Nat.succ_add] using Counted.smallest (ih second)
  | larger i legal _ ih => simpa [Nat.succ_add] using Counted.larger i legal (ih second)

#print axioms chunk_sound
#print axioms combine

end HanoiSubstitution.Route
