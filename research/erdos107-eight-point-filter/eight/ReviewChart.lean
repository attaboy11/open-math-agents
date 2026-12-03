import Mathlib

namespace SentinelChart

noncomputable section

/-- Coordinates in a positively oriented basis given by the two endpoint vectors
and the added terminal vector. -/
structure V where
  a : ℝ
  b : ℝ
  c : ℝ

def den (v : V) := v.a + v.b
def x (v : V) := v.b / den v
def y (v : V) := v.c / den v
def det (u v w : V) := u.a*(v.b*w.c-v.c*w.b) - u.b*(v.a*w.c-v.c*w.a) + u.c*(v.a*w.b-v.b*w.a)
def area (u v w : V) := (x v-x u)*(y w-y u)-(x w-x u)*(y v-y u)

theorem chart_area (p q r : V) (hp : den p ≠ 0) (hq : den q ≠ 0) (hr : den r ≠ 0) :
    area p q r = det p q r / (den p * den q * den r) := by
  dsimp only [area,x,y,det]
  field_simp [hp,hq,hr]
  dsimp [den]
  ring

theorem chart_order (p q : V) (hp : 0 < den p) (hq : 0 < den q)
    (h : 0 < p.a*q.b - p.b*q.a) : x p < x q := by
  rw [x,x,div_lt_div_iff₀ hp hq]
  dsimp [den]
  linarith

/-- Terminal pair determinants order the reconstructed horizontal coordinates.
Triple signs of the reconstructed points agree with the input determinants. -/
theorem reconstruct {n : Nat} (v : Fin n → V) (hs : ∀ i, 0 < den (v i))
    (hp : ∀ i j, i < j → 0 < (v i).a*(v j).b - (v i).b*(v j).a) :
    StrictMono (fun i => x (v i)) ∧
    ∀ i j k, (0 < area (v i) (v j) (v k) ↔ 0 < det (v i) (v j) (v k)) := by
  refine ⟨fun i j hij => chart_order _ _ (hs i) (hs j) (hp i j hij), ?_⟩
  intro i j k
  rw [chart_area _ _ _ (hs i).ne' (hs j).ne' (hs k).ne']
  exact div_pos_iff_of_pos_right (mul_pos (mul_pos (hs i) (hs j)) (hs k))

/-- Unnormalized Cramer coordinates. The common factor is the positive
determinant of the basis, so the chart can be formed without solving a linear system. -/
def lift (l r u v : V) : V := ⟨det v r u, det l v u, det l r v⟩

theorem lifted_pair (l r u p q : V) :
    (lift l r u p).a*(lift l r u q).b - (lift l r u p).b*(lift l r u q).a =
      det l r u * det p q u := by
  dsimp [lift,det]
  ring

set_option maxHeartbeats 2000000 in
theorem lifted_triple (l r u p q z : V) :
    det (lift l r u p) (lift l r u q) (lift l r u z) =
      det l r u ^ 2 * det p q z := by
  dsimp [lift,det]
  ring

theorem det_repeat (l u : V) : det l l u = 0 := by
  dsimp [det]
  ring

/-- A real-vector realization of the terminal-positive extension gives an affine
realization respecting the original increasing horizontal order, for eight old labels. -/
theorem terminal_positive_chart (v : Fin 8 → V) (u : V)
    (terminal : ∀ i j, i < j → 0 < det (v i) (v j) u) :
    ∃ X Y : Fin 8 → ℝ, StrictMono X ∧ ∀ i j k,
      (0 < (X j-X i)*(Y k-Y i)-(X k-X i)*(Y j-Y i) ↔ 0 < det (v i) (v j) (v k)) := by
  let w (i : Fin 8) := lift (v 0) (v 7) u (v i)
  have hD := terminal 0 7 (by decide)
  have hs (i : Fin 8) : 0 < den (w i) := by
    change 0 < det (v i) (v 7) u + det (v 0) (v i) u
    by_cases h0 : i = 0
    · subst i
      simpa [det_repeat] using hD
    by_cases h7 : i = 7
    · subst i
      simpa [det_repeat] using hD
    exact add_pos (terminal i 7 (by omega)) (terminal 0 i (by omega))
  have hp (i j : Fin 8) (hij : i < j) : 0 < (w i).a*(w j).b - (w i).b*(w j).a := by
    change 0 < (lift _ _ _ _).a*(lift _ _ _ _).b-(lift _ _ _ _).b*(lift _ _ _ _).a
    rw [lifted_pair]
    exact mul_pos hD (terminal i j hij)
  obtain ⟨hmono,harea⟩ := reconstruct w hs hp
  refine ⟨fun i => x (w i), fun i => y (w i), hmono, ?_⟩
  intro i j k
  change 0 < area (w i) (w j) (w k) ↔ _
  rw [harea, show det (w i) (w j) (w k) = _ from lifted_triple (v 0) (v 7) u _ _ _]
  exact mul_pos_iff_of_pos_left (pow_pos hD 2)

/-- The affine vectors (1,x,y) together with the vertical direction (0,0,1)
give the converse. Both statements prescribe the table on labeled triples. -/
theorem ordered_iff_terminal (positive : Fin 8 → Fin 8 → Fin 8 → Prop) :
    (∃ X Y : Fin 8 → ℝ, StrictMono X ∧ ∀ i j k,
      (0 < (X j-X i)*(Y k-Y i)-(X k-X i)*(Y j-Y i) ↔ positive i j k)) ↔
    (∃ (v : Fin 8 → V) (u : V), (∀ i j, i < j → 0 < det (v i) (v j) u) ∧
      ∀ i j k, (0 < det (v i) (v j) (v k) ↔ positive i j k)) := by
  constructor
  · rintro ⟨X,Y,mono,h⟩
    let v (i : Fin 8) : V := ⟨1, X i, Y i⟩
    refine ⟨v, ⟨0,0,1⟩, ?_, ?_⟩
    · intro i j hij
      simpa [v,det] using sub_pos.mpr (mono hij)
    · intro i j k
      have E : det (v i) (v j) (v k) = (X j-X i)*(Y k-Y i)-(X k-X i)*(Y j-Y i) := by
        dsimp [v,det]
        ring
      rw [E]
      exact h i j k
  · rintro ⟨v,u,hp,ht⟩
    obtain ⟨X,Y,mono,h⟩ := terminal_positive_chart v u hp
    exact ⟨X,Y,mono,fun i j k => (h i j k).trans (ht i j k)⟩

end
end SentinelChart

#print axioms SentinelChart.terminal_positive_chart
#print axioms SentinelChart.ordered_iff_terminal
