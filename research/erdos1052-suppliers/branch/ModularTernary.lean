import Precision
/-!
## A congruence obstruction near half the ternary exponent

Same path as in Precision, now measuring divisibility by two while
the source uses a power of three.
-/
namespace UnitaryCore.Precision

lemma Path.rough {a b d R u K : ℕ} (p : Path a b d) (kp : 0<K)
    (rp : 0 < R) (eq : R+K*b=u*a) : a ≤ R*(4*K)^d := by
  induction p generalizing u with
  | root a pos =>
    have up : 0 < u := Nat.pos_of_mul_pos_right (by omega : 0 < u*a)
    have := Nat.mul_le_mul_right a (show 1 ≤ u from up)
    simpa using this.trans (show u*a ≤ R by simpa using eq.symm.le)
  | @step a b d h l ge ev ih =>
    have up : 0 < u := Nat.pos_of_mul_pos_right (by omega : 0 < u*(a*l))
    have eq' : R+K*(b+a)=u*l*a := by rw [eq];ring
    have ul : K < u*l := by
      by_contra! no
      nlinarith only [eq',rp,Nat.mul_le_mul_right a no,Nat.zero_le (K*b)]
    have new : R+K*b=(u*l-K)*a := by
      rw [Nat.sub_mul]
      rw [mul_add] at eq'
      omega
    by_cases big : 4*K < l
    · have left : a*l ≤ R*2 := by
        nlinarith only [eq',Nat.mul_le_mul_right (a*l) (show 1 ≤ u from up),
          Nat.mul_le_mul_right a big.le, Nat.mul_le_mul_left K h.less.le]
      exact left.trans (Nat.mul_le_mul_left _ ((show 2 ≤ 4*K by omega).trans
        (Nat.le_self_pow (by omega) (4*K))))
    · rw [pow_succ,←mul_assoc]
      exact Nat.mul_le_mul (ih new) (le_of_not_gt big)


lemma Path.scale {a b d : ℕ} (h : Path a b d) {W : ℕ} (pw : 0 < W) :
    Path (W*a) (W*b) d := by
  induction h with
  | root a ha => rw [mul_zero]; exact Path.root _ (Nat.mul_pos pw ha)
  | @step a b d e l ge ev ih =>
    rw [← mul_assoc,mul_add]
    exact ih.step l ge ev

lemma cap {x k j p : ℕ} {S : Finset ℕ} (H : Packet x k j S) (hp : p ∈ S) : p ≤ x := by
  obtain ⟨a,b,d,h,e⟩ := trace H hp
  have ab := h.less
  have ap : 1 ≤ a := by omega
  have h1 := Nat.mul_le_mul_right (p-1) ap
  rw [one_mul,Nat.mul_sub,mul_one,←e] at h1
  have big := H.big p hp
  omega

/-- Any divisor W of the source smaller than the selected supplier occurs
away from its ancestor path. Its contribution is retained in the congruence. -/
theorem ternary_distance {m c p j k : ℕ} {S : Finset ℕ}
    (H : Packet (1+3^(2*m+c)) k j S) (large : 2 ≤ m)
    (hp : p ∈ S) (dv : 3^m ∣ 1+p) {W : ℕ} (wp : W < p) (wd : W ∣ 1+3^(2*m+c)) :
    ∃ u n z : ℕ, 0<u ∧ u<3^(c+1) ∧ m ≤ (c+2)*n ∧
      3^m ≤ (4*3^c)^(n-1)*(8*3^c) ∧ W*2^n ∣ 3^(m+c)+u ∧ 2 ∣ z ∧ 1+p=3^m*z ∧ (W*2^(n-1))*z ∣ 3^(m+c)+u ∧
      3^c < z*u ∧ (c+2 ≤ m → z*u ≤ 2*3^c) := by
  obtain ⟨z,dz⟩ := dv
  obtain ⟨x,wx⟩ := wd
  have pos := H.positive
  rw [wx] at pos H
  have wpos := Nat.pos_of_mul_pos_right pos
  obtain ⟨U,V,_,_,_,un,_,_,_,_,A,B⟩ := H.split
  have pv : p ∈ V := by
    rw [←un] at hp
    exact (Finset.mem_union.mp hp).resolve_left (fun pu => wp.not_ge (cap A pu))
  obtain ⟨a',b',d,h',e'⟩ := trace B pv
  let a := W*a'
  let b := W*b'
  have h : Path a b d := h'.scale wpos
  have eq : 1+3^(2*m+c)+b=a*p := by
    dsimp [a,b]
    rw [wx,←mul_add,e',mul_assoc]
  have wda : W*2^d ∣ a := Nat.mul_dvd_mul (dvd_refl _) h'.powers
  rw [pow_add,show (3:ℕ)^(2*m)=3^m*3^m by rw [two_mul,pow_add]] at eq
  have big : 8 ≤ 3^m := le_trans (by decide : 8 ≤ 3^2)
    (Nat.pow_le_pow_right (by decide) large)
  obtain ⟨u,up,ul,za,mu,id⟩ := numerical h.less (by positivity) big eq dz
  have rr := h.rough (by positivity) (by positivity) id
  have even : 2 ∣ z := by
    have ev := Nat.odd_iff.mp ((H.prime p hp).odd_of_ne_two (by have := H.big p hp;omega))
    have e : 2 ∣ 3^m*z := by rw [←dz];omega
    exact (Nat.prime_two.dvd_mul.mp e).resolve_left
      (fun div => (by decide : ¬2 ∣ (3:ℕ)) (Nat.prime_two.dvd_of_dvd_pow div))
  have bound : u^2+3^c ≤ 4*3^c*u := by
    nlinarith only [Nat.mul_le_mul_right u ul.le,
      Nat.mul_le_mul_left (3^c) (show 1 ≤ u from up)]
  have top : 3^m*u ≤ ((4*3^c)^d*(8*3^c))*u := by
    calc
      _ ≤ 2*a := mu
      _ ≤ 2*((u^2+3^c)*(4*3^c)^d) := Nat.mul_le_mul_left 2 rr
      _ ≤ 2*((4*3^c*u)*(4*3^c)^d) :=
        Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ bound)
      _ = _ := by ring
  have core := Nat.le_of_mul_le_mul_right top up
  refine ⟨u,d+1,z,up,by rw [pow_succ'];exact ul,?_,?_,?_,even,dz,?_,?_,?_⟩
  · have cmp : 3^m ≤ 3^((c+2)*(d+1)) := by
      rw [pow_mul,pow_succ,pow_add]
      exact core.trans (Nat.mul_le_mul (Nat.pow_le_pow_left
        (by rw [mul_comm 4];exact Nat.mul_le_mul_left _ (by decide)) d)
        (by rw [mul_comm 8];exact Nat.mul_le_mul_left _ (by decide)))
    exact (Nat.pow_le_pow_iff_right (by decide : 1<3)).mp cmp
  · simpa only [Nat.add_sub_cancel] using core
  · rw [pow_add (3:ℕ),← za,pow_succ']
    rw [show W*(2*2^d)=2*(W*2^d) by ring]
    exact Nat.mul_dvd_mul even wda
  · rw [pow_add,←za,mul_comm z,show d+1-1=d by omega]
    exact Nat.mul_dvd_mul wda (dvd_refl _)
  · by_contra! small
    rw [Nat.sub_eq_zero_of_le small,zero_mul] at id
    have : 0 < u^2+3^c+3^c*b := by positivity
    omega
  · intro cm
    have big' := Nat.pow_le_pow_right (by decide : 0<3) cm
    rw [pow_add] at big'
    have low : 2*u < 3^m := by norm_num at big';omega
    by_contra! high
    have top := Nat.mul_le_mul_left (3^m) (show 2*3^c+1 ≤ z*u by omega)
    nlinarith only [za,low,top,Nat.mul_le_mul_left z mu]

#print axioms ternary_distance


set_option exponentiation.threshold 900 in
set_option maxRecDepth 3000 in
theorem ternary_764 {p j k : ℕ} {S : Finset ℕ}
    (H : Packet (1+3^764) k j S) (hp : p ∈ S) : ¬ 3^373 ∣ 1+p := by
  intro dv
  have high : 82 < p := by have := Nat.le_of_dvd (by omega : 0 < 1+p) dv;omega
  obtain ⟨u,n,z,up,_,ec,top,dd,ev,dz,_,_,hi⟩ :=
    ternary_distance (m:=373) (c:=18) (p:=p) (S:=S) (k:=k) (j:=j) H (by decide) hp dv
      high (by decide)
  have n19 : 20 ≤ n := by
    by_contra! small
    have bad := top.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right
      (by decide : 0 < 4*3^18) (show n-1 ≤ 18 by omega)))
    exact (by decide : ¬ (3:ℕ)^373 ≤ (4*3^18)^18*(8*3^18)) bad
  have ds := (Nat.mul_dvd_mul (dvd_refl _) (Nat.pow_dvd_pow 2 n19)).trans dd
  have large : 58670453 ≤ u := by omega
  have zpos := Nat.pos_of_mul_pos_left (show 0 < 3^373*z by rw [←dz];omega)
  have upper := hi (by decide)
  have zbound : z ≤ 13 := by
    have := Nat.mul_le_mul_left z large
    omega
  have bad (q : ℕ) (h1 : 1 < q) (h2 : q < 3^373*z-1)
      (h3 : q ∣ 3^373*z-1) : False := by
    rw [←dz] at h2 h3
    have div := (Nat.dvd_prime (H.prime p hp)).mp (show q ∣ p by simpa using h3)
    omega
  have choices : z=2 ∨ z=4 ∨ z=6 ∨ z=8 ∨ z=10 ∨ z=12 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl
  · exact bad 5 (by decide) (by decide) (by decide)
  · exact bad 1031 (by decide) (by decide) (by decide)
  · exact bad 47 (by decide) (by decide) (by decide)
  · exact bad 53 (by decide) (by decide) (by decide)
  · exact bad 359 (by decide) (by decide) (by decide)
  · exact bad 5 (by decide) (by decide) (by decide)

#print axioms ternary_764
end UnitaryCore.Precision
