import Std

/-!
# Four-point lines on two integer parabolas

@dotneet proposed studying parallel parabolas through their secant parameters in team note 411136.
This file proves a classification, an exact interval count and a uniform
bound for two translates of the same parabola in Erdős problem 101.
-/

namespace TwoParabolas

/-- The point with abscissa x and ordinate x²+h lies on the implicit line. -/
def Incident (A B D h x : Int) : Prop := A*x + B*(x*x+h) = D

private theorem secant_coefficients {A B D h a d : Int}
    (had : a < d) (ha : Incident A B D h a) (hd : Incident A B D h d) :
    A = -B*(a+d) ∧ D = B*(h-a*d) := by
  unfold Incident at ha hd
  have hz : (A+B*(a+d))*(d-a) = 0 := by
    calc
      _ = (A*d+B*(d*d+h)) - (A*a+B*(a*a+h)) := by grind
      _ = 0 := by rw [ha,hd]; omega
  have hs : A+B*(a+d) = 0 := (Int.mul_eq_zero.mp hz).resolve_right (by omega)
  constructor <;> grind

/-- Every nonvertical line through two points on each parabola arises from
a positive, strictly ordered factor pair of the vertical separation C. -/
theorem classify {A B D C a b c d : Int} (hB : B ≠ 0) (hC : 0 < C)
    (had : a < d) (hbc : b < c)
    (ha : Incident A B D 0 a) (hd : Incident A B D 0 d)
    (hb : Incident A B D C b) (hc : Incident A B D C c) :
    a < b ∧ b < c ∧ c < d ∧ A = -B*(a+d) ∧ D = B*(-a*d) ∧
    ∃ u v : Int, 0 < u ∧ u < v ∧ u*v = C ∧
      b = a+u ∧ c = a+v ∧ d = a+u+v := by
  obtain ⟨hA, hD⟩ := secant_coefficients had ha hd
  obtain ⟨hA', hD'⟩ := secant_coefficients hbc hb hc
  have sum : a+d = b+c :=
    Int.eq_of_mul_eq_mul_left (Int.neg_ne_zero.mpr hB) (hA.symm.trans hA')
  have prod : 0-a*d = C-b*c := Int.eq_of_mul_eq_mul_left hB (hD.symm.trans hD')
  let u := b-a
  let v := c-a
  have uv : u*v=C := by
    dsimp [u,v]
    have dd : d=b+c-a := by omega
    rw [dd] at prod
    grind
  have hu : 0 < u := by
    by_cases hup : 0 < u
    · exact hup
    · have vpos : 0 ≤ v := by dsimp [u] at hup; dsimp [v]; omega
      have un : u ≤ 0 := by omega
      have bad := Int.mul_nonpos_of_nonpos_of_nonneg un vpos
      omega
  dsimp [u] at hu
  refine ⟨by omega, hbc, by omega, hA, by grind, u, v, hu, ?_, uv, ?_, ?_, ?_⟩ <;>
    dsimp [u,v] <;> omega

/-- Conversely, each factor pair constructs four ordered incident abscissae.
The line is in slope-intercept form y=(a+d)x-ad. -/
theorem construct (a u v : Int) (hu : 0 < u) (huv : u < v) :
    let b := a+u
    let c := a+v
    let d := a+u+v
    let C := u*v
    a < b ∧ b < c ∧ c < d ∧ 0 < C ∧
      Incident (-(a+d)) 1 (-a*d) 0 a ∧ Incident (-(a+d)) 1 (-a*d) 0 d ∧
      Incident (-(a+d)) 1 (-a*d) C b ∧ Incident (-(a+d)) 1 (-a*d) C c := by
  dsimp only
  refine ⟨by omega, by omega, by omega, Int.mul_pos hu (by omega), ?_, ?_, ?_, ?_⟩ <;>
    unfold Incident <;> grind

end TwoParabolas

namespace TwoParabolas

/-- Positive factorizations with different factors, listed once with the smaller factor first. -/
def properFactorPairs (C : Nat) : List (Nat × Nat) :=
  ((List.range (C+1)).filter
    (fun u => decide (0 < u ∧ u < C/u ∧ u ∣ C))).map (fun u => (u, C/u))

theorem mem_properFactorPairs {C u v : Nat} :
    (u,v) ∈ properFactorPairs C ↔ 0 < u ∧ u < v ∧ u*v = C := by
  constructor
  · intro hp
    obtain ⟨k, hk, hkv⟩ := List.mem_map.mp hp
    obtain ⟨_, valid⟩ := List.mem_filter.mp hk
    obtain ⟨positive, proper, div⟩ := of_decide_eq_true valid
    cases hkv
    exact ⟨positive, proper, Nat.mul_div_cancel_left' div⟩
  · rintro ⟨hp, hlt, he⟩
    have hc : 0 < C := he ▸ Nat.mul_pos hp (by omega)
    have div : u ∣ C := ⟨v, he.symm⟩
    have second : C/u=v := he ▸ Nat.mul_div_cancel_left v hp
    refine List.mem_map.mpr ⟨u, List.mem_filter.mpr ⟨?_, ?_⟩, by simp [second]⟩
    · exact List.mem_range.mpr (by have := Nat.le_of_dvd hc div; omega)
    · exact decide_eq_true ⟨hp, second ▸ hlt, div⟩

/-- Integer slope and intercept determined by a base left endpoint and two positive offsets. -/
def secantOf (a : Int) (u v : Nat) : Int × Int :=
  (2*a + (u:Int) + v, -a * (a+u+v))

/-- Enumerate one candidate line per base left endpoint and proper factorization. -/
def candidateLines (X : List Int) (C : Nat) : List (Int × Int) :=
  X.flatMap fun a => (properFactorPairs C).map fun t => secantOf a t.1 t.2

theorem candidateLines_length (X : List Int) (C : Nat) :
    (candidateLines X C).length = X.length * (properFactorPairs C).length := by
  induction X with
  | nil => simp [candidateLines]
  | cons a X ih =>
    simp only [candidateLines, List.flatMap_cons, List.length_append, List.length_map] at *
    rw [ih, List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm]

/-- The geometric input is just an encoding of every counted line. This bound
does not assume that all candidates satisfy the endpoint-membership conditions. -/
theorem factor_pair_line_count (X : List Int) (C : Nat) (lines : List (Int × Int))
    (distinct : lines.Nodup)
    (covers : ∀ l ∈ lines, ∃ a ∈ X, ∃ u v : Nat,
      0 < u ∧ u < v ∧ u*v = C ∧ l = secantOf a u v) :
    lines.length ≤ X.length * (properFactorPairs C).length := by
  rw [← candidateLines_length]
  apply distinct.length_le_of_subset
  intro l hl
  obtain ⟨a, ha, u, v, pos, ordered, fact, rep⟩ := covers l hl
  apply List.mem_flatMap.mpr
  refine ⟨a, ha, List.mem_map.mpr ⟨(u,v), ?_, rep.symm⟩⟩
  exact mem_properFactorPairs.mpr ⟨pos, ordered, fact⟩

end TwoParabolas

namespace TwoParabolas

private theorem roots_eq {a d b e : Int} (ad : a < d) (be : b < e)
    (sum : a+d = b+e) (prod : a*d = b*e) : a=b ∧ d=e := by
  have zero : (a-b)*(a-e)=0 := by
    have H : a*(b+e) = a*(a+d) := by rw [sum]
    grind
  rcases Int.mul_eq_zero.mp zero with hb | he
  · omega
  · omega

/-- The ordered lower roots recover the base endpoint; the ordered offsets
    are then recovered from their sum and their common product. -/
theorem secantOf_inj {C a b u v r s : Nat} (hu : 0<u) (huv : u<v)
    (huvC : u*v=C) (hr : 0<r) (hrs : r<s) (hrsC : r*s=C)
    (eq : secantOf a u v = secantOf b r s) : a=b ∧ u=r ∧ v=s := by
  have slope := congrArg Prod.fst eq
  have intercept := congrArg Prod.snd eq
  dsimp [secantOf] at slope intercept
  have endpoints := roots_eq (a:=(a:Int)) (d:=(a:Int)+u+v) (b:=(b:Int)) (e:=(b:Int)+r+s)
    (by omega) (by omega) (by omega) (by grind)
  have products : (u:Int)*v = (r:Int)*s := by
    have q := congrArg Int.ofNat (huvC.trans hrsC.symm)
    simpa using q
  have offsets := roots_eq (a:=(u:Int)) (d:=(v:Int)) (b:=(r:Int)) (e:=(s:Int))
    (by omega) (by omega) (by omega) products
  omega

end TwoParabolas

namespace TwoParabolas

private def disc (l : Int × Int) : Int := l.1*l.1 + 4*l.2

private theorem secant_disc (a : Int) (u v : Nat) :
    disc (secantOf a u v) = ((u:Int)+v)*((u:Int)+v) := by
  unfold disc secantOf
  grind

/-- The line determines the ordered key: its discriminant gives the
positive endpoint difference, and the roots of the offset quadratic are ordered. -/
theorem secantOf_inj_int {a b : Int} {u v s t : Nat} (huv : u<v) (hst : s<t)
    (prod : u*v=s*t) (line : secantOf a u v = secantOf b s t) :
    a=b ∧ u=s ∧ v=t := by
  have hslope := congrArg Prod.fst line
  change 2*a+(u:Int)+v = 2*b+s+t at hslope
  have hsquare := congrArg disc line
  rw [secant_disc, secant_disc] at hsquare
  have sum : (u:Int)+v = (s:Int)+t := by
    have z : (((u:Int)+v)-((s:Int)+t))*(((u:Int)+v)+((s:Int)+t))=0 := by grind
    rcases Int.mul_eq_zero.mp z with l|r <;> omega
  have peq := congrArg Int.ofNat prod
  change (u:Int)*v = (s:Int)*t at peq
  have z : ((u:Int)-s)*((u:Int)-t)=0 := by
    have se : (t:Int) = (u:Int)+v-s := by omega
    rw [se] at *
    grind
  rcases Int.mul_eq_zero.mp z with eq|eq <;> omega

end TwoParabolas

namespace TwoParabolas

/-- Integral slope and intercept recovered from four incidences, with natural-number
factors in the form needed by the enumeration. -/
theorem encode_secant {C : Nat} {a b c d m t : Int}
    (hC : 0 < C) (had : a < d) (hbc : b < c)
    (ha : Incident (-m) 1 t 0 a) (hd : Incident (-m) 1 t 0 d)
    (hb : Incident (-m) 1 t C b) (hc : Incident (-m) 1 t C c) :
    ∃ u v : Nat, 0 < u ∧ u < v ∧ u*v=C ∧ (m,t)=secantOf a u v := by
  obtain ⟨_, _, _, slope, intercept, u, v, hu, huv, fact, _, _, last⟩ :=
    classify (by decide) (show 0 < (C : Int) by omega) had hbc ha hd hb hc
  have hU := Int.toNat_of_nonneg (a:=u) (by omega)
  have hV := Int.toNat_of_nonneg (a:=v) (by omega)
  refine ⟨u.toNat,v.toNat,by omega,by omega,?_,?_⟩
  · apply Int.natCast_inj.mp
    simpa only [Int.natCast_mul,hU,hV] using fact
  · unfold secantOf
    rw [hU,hV]
    rw [last] at slope intercept
    apply Prod.ext <;> simp <;> grind

/-- Bound the number of distinct lines meeting both parabolas twice. Only
the left endpoint of the base secant is needed for the estimate. -/
theorem ordered_secant_count (X : List Int) {C : Nat} (hC : 0 < C)
    (lines : List (Int × Int)) (distinct : lines.Nodup)
    (incidences : ∀ l ∈ lines, ∃ a ∈ X, ∃ b c d : Int,
      a < d ∧ b < c ∧ Incident (-l.1) 1 l.2 0 a ∧ Incident (-l.1) 1 l.2 0 d ∧
      Incident (-l.1) 1 l.2 C b ∧ Incident (-l.1) 1 l.2 C c) :
    lines.length ≤ X.length * (properFactorPairs C).length := by
  apply factor_pair_line_count X C lines distinct
  intro l hl
  obtain ⟨a, hx, b, c, d, lo, hi, ha, hd, hb, hc⟩ := incidences l hl
  exact ⟨a, hx, encode_secant hC lo hi ha hd hb hc⟩

end TwoParabolas

namespace TwoParabolas

/-- One line for each proper factor pair and each admissible left endpoint. -/
def intervalLines (M C : Nat) : List (Int × Int) :=
  (properFactorPairs C).flatMap fun uv =>
    (List.range (M+1-uv.1-uv.2)).map fun (a : Nat) => secantOf a uv.1 uv.2

theorem intervalLines_length (M C : Nat) :
    (intervalLines M C).length =
      ((properFactorPairs C).map (fun uv => M+1-uv.1-uv.2)).sum := by
  simp [intervalLines]

theorem mem_intervalLines {M C : Nat} {l : Int × Int} :
    l ∈ intervalLines M C ↔
      ∃ a u v : Nat, 0 < u ∧ u < v ∧ u*v=C ∧ a+u+v ≤ M ∧ secantOf a u v = l := by
  constructor
  · intro h
    obtain ⟨⟨u,v⟩, hpair, hl⟩ := List.mem_flatMap.mp h
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hl
    obtain ⟨hp, hlt, hprod⟩ := mem_properFactorPairs.mp hpair
    have bound := List.mem_range.mp ha
    dsimp only at bound
    exact ⟨a,u,v,hp,hlt,hprod,by omega,rfl⟩
  · rintro ⟨a,u,v,hp,hlt,hprod, bound, rfl⟩
    apply List.mem_flatMap.mpr
    refine ⟨(u,v), mem_properFactorPairs.mpr ⟨hp,hlt,hprod⟩, List.mem_map.mpr ⟨a,?_,rfl⟩⟩
    apply List.mem_range.mpr
    dsimp only
    omega

private theorem factorPairs_nodup (C : Nat) : (properFactorPairs C).Nodup := by
  apply List.pairwise_map.mpr
  apply (List.nodup_range.filter _).imp
  intro a b neq eq
  exact neq (congrArg Prod.fst eq)

private theorem nodup_of_unique (M C : Nat)
    (unique : ∀ {a b u v r s : Nat}, 0<u → u<v → u*v=C → 0<r → r<s → r*s=C →
      secantOf a u v = secantOf b r s → a=b ∧ u=r ∧ v=s) :
    (intervalLines M C).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro uv hpair
    obtain ⟨hu, huv, hc⟩ := mem_properFactorPairs.mp hpair
    apply List.pairwise_map.mpr
    apply List.nodup_range.imp
    intro a b ne eq
    exact ne (unique hu huv hc hu huv hc eq).1
  · apply (factorPairs_nodup C).imp_of_mem
    intro uv rs huv hrs ne x hx y hy eq
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
    obtain ⟨hu,hv,hc⟩ := mem_properFactorPairs.mp huv
    obtain ⟨hr,hs,hc'⟩ := mem_properFactorPairs.mp hrs
    exact ne (Prod.ext (unique hu hv hc hr hs hc' eq).2.1 (unique hu hv hc hr hs hc' eq).2.2)

theorem intervalLines_nodup (M C : Nat) : (intervalLines M C).Nodup :=
  nodup_of_unique M C secantOf_inj

/-- Two distinct abscissae in the interval on each of the two curves. -/
def HitsBothTwice (M C : Nat) (l : Int × Int) : Prop :=
  ∃ a b c d : Nat, a < d ∧ d ≤ M ∧ b < c ∧ c ≤ M ∧
    Incident (-l.1) 1 l.2 0 a ∧ Incident (-l.1) 1 l.2 0 d ∧
    Incident (-l.1) 1 l.2 C b ∧ Incident (-l.1) 1 l.2 C c

theorem mem_intervalLines_iff_four_hits {M C : Nat} (hC : 0 < C) (l : Int × Int) :
    l ∈ intervalLines M C ↔ HitsBothTwice M C l := by
  rw [mem_intervalLines]
  constructor
  · rintro ⟨a,u,v,hu,huv,hprod,hM,rfl⟩
    obtain ⟨_,_,_,_,p1,p2,p3,p4⟩ := construct (a:Int) (u:Int) (v:Int) (by omega) (by omega)
    refine ⟨a,a+u,a+v,a+u+v,by omega,hM,by omega,by omega,?_,?_,?_,?_⟩ <;>
      simp only [secantOf, ← hprod, Int.natCast_add, Int.natCast_mul] <;>
      unfold Incident at * <;> grind
  · rintro ⟨a,b,c,d,had,hM,hbc,_,ha,hd,hb,hc⟩
    obtain ⟨_,_,_,hs,hi,u,v,hu,huv,hprod,_,_,hd'⟩ :=
      classify (by decide : (1:Int) ≠ 0) (by omega : (0:Int) < C)
        (by omega : (a:Int) < d) (by omega : (b:Int) < c) ha hd hb hc
    refine ⟨a,u.toNat,v.toNat,by omega,by omega,?_,by omega,?_⟩
    · apply Int.ofNat_inj.mp
      simpa [Int.natCast_mul, Int.toNat_of_nonneg (by omega : 0 ≤ u),
        Int.toNat_of_nonneg (by omega : 0 ≤ v)] using hprod
    · apply Prod.ext <;> simp only [secantOf, Int.toNat_of_nonneg (by omega : 0 ≤ u),
        Int.toNat_of_nonneg (by omega : 0 ≤ v)] <;> grind

/-- Every duplicate-free list of precisely the four-point lines has the divisor-sum length. -/
theorem exact_interval_count {M C : Nat} (hC : 0 < C) (lines : List (Int × Int))
    (distinct : lines.Nodup) (exactly : ∀ l, l ∈ lines ↔ HitsBothTwice M C l) :
    lines.length = ((properFactorPairs C).map (fun uv => M+1-uv.1-uv.2)).sum := by
  rw [← intervalLines_length]
  apply Nat.le_antisymm
  · apply distinct.length_le_of_subset
    intro l hl
    exact (mem_intervalLines_iff_four_hits hC l).mpr ((exactly l).mp hl)
  · apply (intervalLines_nodup M C).length_le_of_subset
    intro l hl
    exact (exactly l).mpr ((mem_intervalLines_iff_four_hits hC l).mp hl)

end TwoParabolas

namespace TwoParabolas

private theorem roots_give_slope {A B D h x y : Int} (xy : x ≠ y)
    (hx : Incident A B D h x) (hy : Incident A B D h y) : A+B*(x+y)=0 := by
  unfold Incident at hx hy
  have zero : (A+B*(x+y))*(x-y)=0 := by
    calc
      _ = (A*x+B*(x*x+h)) - (A*y+B*(y*y+h)) := by grind
      _ = 0 := by rw [hx, hy]; omega
  exact (Int.mul_eq_zero.mp zero).resolve_right (by omega)

/-- Through two distinct points at one height, every other incident abscissa
at that height equals one of the two roots. Includes vertical lines. -/
theorem incident_third_eq {A B D h x y z : Int} (proper : A ≠ 0 ∨ B ≠ 0)
    (xy : x ≠ y) (hx : Incident A B D h x) (hy : Incident A B D h y)
    (hz : Incident A B D h z) : z=x ∨ z=y := by
  by_cases zx : z=x
  · exact Or.inl zx
  · right
    have eq1 := roots_give_slope xy hx hy
    have eq2 := roots_give_slope zx hz hx
    have nz : B ≠ 0 := by
      intro bz
      rw [bz] at eq1
      simp only [Int.zero_mul, Int.add_zero] at eq1
      exact proper.elim (fun az => az eq1) (fun nonzero => nonzero bz)
    have zy : B*(z-y)=0 := by grind
    have eq := (Int.mul_eq_zero.mp zy).resolve_left nz
    omega

theorem level_incidence_count {A B D h : Int} (proper : A ≠ 0 ∨ B ≠ 0)
    (xs : List Int) (nodup : xs.Nodup) (incident : ∀ x ∈ xs, Incident A B D h x) :
    xs.length ≤ 2 := by
  rcases xs with _ | ⟨x, _ | ⟨y, _ | ⟨z, zs⟩⟩⟩ <;> try simp
  simp only [List.nodup_cons, List.mem_cons, not_or] at nodup
  have rep := incident_third_eq proper nodup.1.1
    (incident x (by simp)) (incident y (by simp)) (incident z (by simp))
  rcases rep with h1|h2 <;> simp_all

/-- Across two copies of the parabola there are at most four incidences, and
four requires exactly two abscissae from each level. -/
theorem no_five_and_four_split {A B D C : Int} (proper : A ≠ 0 ∨ B ≠ 0)
    (lower upper : List Int) (hl : lower.Nodup) (hu : upper.Nodup)
    (lowerHits : ∀ x ∈ lower, Incident A B D 0 x)
    (upperHits : ∀ x ∈ upper, Incident A B D C x) :
    lower.length+upper.length ≤ 4 ∧
      (4 ≤ lower.length+upper.length → lower.length=2 ∧ upper.length=2) := by
  have := level_incidence_count proper lower hl lowerHits
  have := level_incidence_count proper upper hu upperHits
  omega

end TwoParabolas

namespace TwoParabolas

private abbrev Point := Nat × Nat
private def cost (g : Point) := g.1 + g.2
private def before (p q : Point) := p.1 < q.1 ∧ q.2 < p.2
private def gap (p q : Point) : Point := (q.1-p.1, p.2-q.2)

private def gapsFrom (p : Point) : List Point → List Point
  | [] => []
  | q :: qs => gap p q :: gapsFrom q qs

private theorem gaps_length (p : Point) (qs : List Point) :
    (gapsFrom p qs).length = qs.length := by
  induction qs generalizing p with
  | nil => rfl
  | cons q qs ih => simp [gapsFrom, ih]

private theorem grid_length (rows : List Nat) (T : Nat) :
    (rows.flatMap (fun x => (List.range T).map (fun y => (x,y)))).length = rows.length*T := by
  induction rows with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_mul, Nat.add_comm]

private theorem long_cost (gs : List Point) (T : Nat) :
    (gs.filter (fun g => !decide (cost g ≤ T))).length*(T+1) ≤ (gs.map cost).sum := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    by_cases h : cost g ≤ T <;> simp [h, Nat.add_mul] <;> omega

/-- Distinct positive integer steps of total cost at most B obey the short/long bound. -/
theorem distinct_step_bound (gs : List (Nat × Nat)) (T B : Nat)
    (distinct : gs.Nodup) (positive : ∀ g ∈ gs, 0 < g.1 ∧ 0 < g.2)
    (budget : (gs.map (fun g => g.1+g.2)).sum ≤ B) :
    gs.length ≤ T^2 + B/(T+1) := by
  let short (g : Point) := decide (cost g ≤ T)
  let grid := (List.range T).flatMap (fun x => (List.range T).map (fun y => (x,y)))
  have cover : (gs.filter short) ⊆ grid := by
    intro g hg
    obtain ⟨hg, hs⟩ := List.mem_filter.mp hg
    have small : g.1+g.2 ≤ T := of_decide_eq_true hs
    have pos := positive g hg
    apply List.mem_flatMap.mpr
    exact ⟨g.1, List.mem_range.mpr (by omega),
      List.mem_map.mpr ⟨g.2, List.mem_range.mpr (by omega), rfl⟩⟩
  have few := (List.filter_sublist.nodup distinct).length_le_of_subset cover
  have size : grid.length = T^2 := by
    change ((List.range T).flatMap _).length = T^2
    rw [grid_length, List.length_range]
    simp [Nat.pow_succ]
  have long := Nat.le_div_iff_mul_le (by omega : 0 < T+1) |>.mpr
    (Nat.le_trans (long_cost gs T) budget)
  have parts := (List.filter_append_perm short gs).length_eq
  simp only [List.length_append] at parts
  change (gs.filter (fun g => !short g)).length ≤ B/(T+1) at long
  omega

/-- A gap on a common product level has a linear relation with its starting point. -/
private theorem gap_balance {p q : Point} (ordered : before p q)
    (level : p.1*p.2=q.1*q.2) :
    (gap p q).1 * p.2 = (p.1+(gap p q).1) * (gap p q).2 := by
  obtain ⟨a,b⟩ := ordered
  have hx : q.1 = p.1+(q.1-p.1) := by omega
  have hy : p.2 = q.2+(p.2-q.2) := by omega
  simp only [gap]
  grind

private theorem gap_origin {p : Point} {qs : List Point} {g : Point}
    (hg : g ∈ gapsFrom p qs) (order : (p::qs).Pairwise before)
    (product : ∀ q ∈ p::qs, q.1*q.2 = C) :
    ∃ u ∈ p::qs, 0 < g.1 ∧ 0 < g.2 ∧ g.1*u.2 = (u.1+g.1)*g.2 := by
  induction qs generalizing p with
  | nil => simp [gapsFrom] at hg
  | cons q qs ih =>
    obtain ⟨pfirst, rest⟩ := List.pairwise_cons.mp order
    rcases List.mem_cons.mp hg with rfl | hg
    · have ord := pfirst q (by simp)
      have bal := gap_balance ord ((product p (by simp)).trans (product q (by simp)).symm)
      obtain ⟨a,b⟩ := ord
      exact ⟨p, by simp, by simp [gap]; omega, by simp [gap]; omega, bal⟩
    · obtain ⟨u, hu, pos, pos', bal⟩ := ih hg rest
        (fun z hz => product z (List.mem_cons_of_mem p hz))
      exact ⟨u, List.mem_cons_of_mem p hu, pos, pos', bal⟩

private theorem gaps_distinct {p : Point} {qs : List Point}
    (order : (p::qs).Pairwise before)
    (product : ∀ q ∈ p::qs, q.1*q.2 = C) : (gapsFrom p qs).Nodup := by
  induction qs generalizing p with
  | nil => simp [gapsFrom]
  | cons q qs ih =>
    obtain ⟨pfirst, rest⟩ := List.pairwise_cons.mp order
    have prodRest := fun u (hu : u ∈ q::qs) => product u (List.mem_cons_of_mem p hu)
    apply List.nodup_cons.mpr
    refine ⟨?_, ih rest prodRest⟩
    intro repeated
    obtain ⟨u, hu, hdx, hdy, balLater⟩ := gap_origin repeated rest prodRest
    have balFirst := gap_balance (pfirst q (by simp)) ((product p (by simp)).trans (product q (by simp)).symm)
    obtain ⟨xEarlier,yLater⟩ := pfirst u hu
    have lhs := Nat.mul_lt_mul_of_pos_left yLater hdx
    have rhs := Nat.mul_lt_mul_of_pos_right (Nat.add_lt_add_right xEarlier (gap p q).1) hdy
    omega

private theorem gaps_cost {p : Point} {qs : List Point} (M : Nat)
    (order : (p::qs).Pairwise before) (bounded : ∀ q ∈ p::qs, q.1 ≤ M) :
    ((gapsFrom p qs).map cost).sum + p.1 ≤ M + p.2 := by
  induction qs generalizing p with
  | nil => simpa [gapsFrom] using (show p.1 ≤ M+p.2 from Nat.le_trans (bounded p (by simp)) (Nat.le_add_right _ _))
  | cons q qs ih =>
    obtain ⟨pfirst, rest⟩ := List.pairwise_cons.mp order
    obtain ⟨a,b⟩ := pfirst q (by simp)
    have remaining := ih rest (fun z hz => bounded z (List.mem_cons_of_mem p hz))
    simp only [gapsFrom, List.map_cons, List.sum_cons, cost, gap]
    change ((gapsFrom q qs).map cost).sum + q.1 ≤ M+q.2 at remaining
    omega

/-- Uniform threshold bound for an increasing list of lattice points on uv=C
inside the positive triangle u+v ≤ M. -/
theorem divisor_chain_bound (points : List (Nat × Nat)) (C M T : Nat)
    (increasing : points.Pairwise (fun p q => p.1 < q.1))
    (onCurve : ∀ p ∈ points, 0 < p.1 ∧ 0 < p.2 ∧ p.1*p.2 = C ∧ p.1+p.2 ≤ M) :
    points.length ≤ 1 + T^2 + (2*M)/(T+1) := by
  cases points with
  | nil => simp
  | cons p qs =>
    have order : (p::qs).Pairwise before := increasing.imp_of_mem (by
      intro x y hx hy earlier
      obtain ⟨_, pos, px, _⟩ := onCurve x hx
      obtain ⟨_, _, py, _⟩ := onCurve y hy
      have rise := Nat.mul_lt_mul_of_pos_right earlier pos
      refine ⟨earlier, ?_⟩
      apply Nat.lt_of_mul_lt_mul_left (a := y.1)
      omega)
    have products := fun q (hq : q ∈ p::qs) => (onCurve q hq).2.2.1
    have bound := distinct_step_bound (gapsFrom p qs) T (2*M) (gaps_distinct order products)
      (by intro g hg; obtain ⟨_, _, x, y, _⟩ := gap_origin hg order products; exact ⟨x,y⟩)
      (by
        have costBound := gaps_cost M order (fun q hq => by have := (onCurve q hq).2.2.2; omega)
        have box := (onCurve p (by simp)).2.2.2
        change ((gapsFrom p qs).map cost).sum ≤ 2*M
        omega)
    rw [gaps_length] at bound
    simp only [List.length_cons]
    omega

end TwoParabolas

namespace TwoParabolas

private theorem weighted_count_bound (M : Nat) (pairs : List (Nat × Nat)) :
    (pairs.map (fun p => M+1-p.1-p.2)).sum ≤
      (M+1) * (pairs.filter (fun p => decide (p.1+p.2 ≤ M))).length := by
  induction pairs with
  | nil => simp
  | cons p pairs ih =>
    by_cases fits : p.1+p.2 ≤ M <;>
      simp [fits, Nat.mul_add] <;> omega

/-- Uniform in the distance C between the two parabolas. -/
theorem intervalLines_uniform_bound (M C T : Nat) :
    (intervalLines M C).length ≤ (M+1)*(1+T^2+(2*M)/(T+1)) := by
  let fits (p : Nat × Nat) := decide (p.1+p.2 ≤ M)
  let chain := (properFactorPairs C).filter fits
  have sorted : (properFactorPairs C).Pairwise (fun p q => p.1 < q.1) := by
    apply List.pairwise_map.mpr
    exact List.pairwise_lt_range.filter _
  have bound := divisor_chain_bound chain C M T (sorted.filter fits) (by
    intro p hp
    obtain ⟨pair, small⟩ := List.mem_filter.mp hp
    obtain ⟨positive, ordered, eq⟩ := mem_properFactorPairs.mp pair
    exact ⟨positive, by omega, eq, of_decide_eq_true small⟩)
  rw [intervalLines_length]
  exact Nat.le_trans (weighted_count_bound M (properFactorPairs C))
    (Nat.mul_le_mul_left _ bound)

/-- At the scale M ≤ k³, the bound is (M+1)(1+3k²). -/
theorem intervalLines_cube_bound (M C k : Nat) (scale : M ≤ k^3) :
    (intervalLines M C).length ≤ (M+1)*(1+3*k^2) := by
  have poly : 2*k^3 ≤ (k+1)*(2*k^2) := by grind
  have div : (2*M)/(k+1) ≤ 2*k^2 :=
    Nat.div_le_of_le_mul (Nat.le_trans (Nat.mul_le_mul_left 2 scale) poly)
  apply Nat.le_trans (intervalLines_uniform_bound M C k)
  apply Nat.mul_le_mul_left
  omega

end TwoParabolas

#print axioms TwoParabolas.classify
#print axioms TwoParabolas.construct
#print axioms TwoParabolas.secantOf_inj_int
#print axioms TwoParabolas.ordered_secant_count
#print axioms TwoParabolas.no_five_and_four_split
#print axioms TwoParabolas.mem_intervalLines_iff_four_hits
#print axioms TwoParabolas.exact_interval_count
#print axioms TwoParabolas.divisor_chain_bound
#print axioms TwoParabolas.intervalLines_uniform_bound
#print axioms TwoParabolas.intervalLines_cube_bound
