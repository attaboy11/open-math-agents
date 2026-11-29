import OMAStatements.S_oeis_a338089

namespace HanoiGate

open OMA.S_oeis_a338089

abbrev Config (n : Nat) := Fin n → Fin 4

def small {n : Nat} (s : Config (n+1)) : Config n := fun i => s i.castSucc

def big {n : Nat} (s : Config (n+1)) : Fin 4 := s (Fin.last n)

def attach {n : Nat} (a : Config n) (p : Fin 4) : Config (n+1) :=
  Fin.lastCases (motive := fun _ => Fin 4) p a

def clear {n : Nat} (a : Config n) (p : Fin 4) : Prop := ∀ i, a i ≠ p ∧ a i ≠ p+1

@[simp] theorem small_attach {n : Nat} (a : Config n) (p : Fin 4) :
    small (attach a p) = a := by
  funext i
  simp [small, attach]

@[simp] theorem big_attach {n : Nat} (a : Config n) (p : Fin 4) :
    big (attach a p) = p := by
  simp [big, attach]

@[simp] theorem attach_small_big {n : Nat} (s : Config (n+1)) :
    attach (small s) (big s) = s := by
  funext i
  induction i using Fin.lastCases <;> simp [attach, small, big]

theorem split_step {n : Nat} {s t : Config (n+1)} (h : Step s t) :
    (big t = big s ∧ Step (small s) (small t)) ∨
    (small t = small s ∧ big t = big s+1 ∧ clear (small s) (big s)) := by
  obtain ⟨d, legal, rfl⟩ := h
  induction d using Fin.lastCases with
  | last =>
    right
    refine ⟨?_, ?_, ?_⟩
    · funext i
      simp [small]
    · simp [big]
    · exact fun i => legal i.castSucc (Fin.castSucc_lt_last i)
  | cast d =>
    left
    refine ⟨?_, d, ?_, ?_⟩
    · simp [big, Function.update_of_ne (Fin.ne_of_gt (Fin.castSucc_lt_last d))]
    · exact fun e he => legal e.castSucc he
    · funext i
      by_cases e : i = d
      · subst i; simp [small]
      · have ne : i.castSucc ≠ d.castSucc := fun eq => e (Fin.castSucc_injective _ eq)
        simp [small, Function.update_of_ne e, Function.update_of_ne ne]

theorem lift_step {n : Nat} {s t : Config n} (p : Fin 4) (h : Step s t) :
    Step (attach s p) (attach t p) := by
  obtain ⟨d, legal, rfl⟩ := h
  refine ⟨d.castSucc, ?_, ?_⟩
  · intro e
    induction e using Fin.lastCases with
    | last => intro he; exact (not_lt_of_ge (le_of_lt (Fin.castSucc_lt_last d)) he).elim
    | cast e => intro he; simpa [attach] using legal e he
  · funext i
    induction i using Fin.lastCases with
    | last => simp [attach, Function.update_of_ne (Fin.ne_of_gt (Fin.castSucc_lt_last d))]
    | cast i =>
      by_cases e : i = d
      · subst i; simp [attach]
      · have ne : i.castSucc ≠ d.castSucc := fun eq => e (Fin.castSucc_injective _ eq)
        simp [attach, Function.update_of_ne e, Function.update_of_ne ne]

theorem cross_step {n : Nat} {a : Config n} {p : Fin 4} (h : clear a p) :
    Step (attach a p) (attach a (p+1)) := by
  refine ⟨Fin.last n, ?_, ?_⟩
  · intro e
    induction e using Fin.lastCases with
    | last => intro he; exact (lt_irrefl _ he).elim
    | cast i => intro _; simpa [attach] using h i
  · funext i
    induction i using Fin.lastCases with
    | last => simp [attach]
    | cast i => simp [attach]

end HanoiGate
