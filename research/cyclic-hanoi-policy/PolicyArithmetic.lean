import PolicyData

/-! Exact recurrence identity for the 70-state cyclic Hanoi route policy. -/
namespace HanoiPolicy

private def samples : Array (Array Nat) := #[
  #[304,219,91,131,76,99,76,45,26,58,45,131,33,15,122,69,224,155,91,45,80,80,140,116,103,76,99,80,80,301,124,80,103,107],
  #[366,137,131,76,99,153,222,131,168,45,131,76,168,122,76,527,201,137,177,26,58,153,162,180,222,208,80,80,80,238,521,390,230,137,118,234],
  #[894,636,263,377,222,285,222,131,76,168,131,377,99,45,354,199,645,447,263,131,230,230,408,338,299,222,285,238,238,882,362,230,299,315],
  #[1059,395,377,222,285,445,640,377,486,131,377,222,486,354,222,1516,579,395,509,76,168,445,470,522,640,600,238,230,238,692,1519,1131,662,395,340,678],
  #[2576,1833,755,1087,640,823,640,377,222,486,377,1087,285,131,1018,577,1862,1283,755,377,668,668,1180,984,863,640,823,692,692,2547,1040,668,863,915],
  #[3052,1133,1087,640,823,1281,1842,1087,1396,377,1087,640,1396,1018,640,4381,1661,1133,1465,222,486,1281,1362,1504,1842,1728,692,668,692,2002,4381,3252,1910,1133,978,1962],
  #[7434,5274,2175,3125,1842,2369,1842,1087,640,1396,1087,3125,823,377,2930,1659,5355,3687,2175,1087,1922,1922,3400,2838,2483,1842,2369,2002,2002,7328,2998,1922,2483,2643],
  #[8777,3263,3125,1842,2369,3685,5300,3125,4018,1087,3125,1842,4018,2930,1842,12602,4775,3263,4213,640,1396,3685,3926,4326,5300,4968,2002,1922,2002,5768,12603,9361,5494,3263,2816,5654],
  #[21380,15167,6251,8987,5300,6811,5300,3125,1842,4018,3125,8987,2369,1087,8426,4773,15396,10603,6251,3125,5528,5528,9788,8172,7143,5300,6811,5768,5768,21097,8620,5528,7143,7611],
  #[25242,9377,8987,5300,6811,10601,15238,8987,11552,3125,8987,5300,11552,8426,5300,36243,13729,9377,12113,1842,4018,10601,11298,12444,15238,14288,5768,5528,5768,16598,36265,26914,15798,9377,8094,16266],
  #[61486,43608,17975,25841,15238,19589,15238,8987,5300,11552,8987,25841,6811,3125,24226,13727,44273,30479,17975,8987,15902,15902,28152,23514,20539,15238,19589,16598,16598,60654,24786,15902,20539,21899],
  #[72575,26963,25841,15238,19589,30477,43816,25841,33214,8987,25841,15238,33214,24226,15238,104232,39467,26963,34829,5300,11552,30477,32502,35778,43816,41080,16598,15902,16598,47740,104263,77383,45430,26963,23276,46790],
  #[176808,125381,51683,74295,43816,56319,43816,25841,15238,33214,25841,74295,19589,8987,69658,39465,127282,87635,51683,25841,45716,45716,80956,67616,59055,43816,56319,47740,47740,174415,71272,45716,59055,62979],
  #[208664,77525,74295,43816,56319,87633,125978,74295,95500,25841,74295,43816,95500,69658,43816,299673,113477,77525,100137,15238,33214,87633,93458,102872,125978,118112,47740,45716,47740,137274,299797,222496,130614,77525,66922,134538],
  #[508338,360486,148591,213613,125978,161929,125978,74295,43816,95500,74295,213613,56319,25841,200274,113475,365959,251959,148591,74295,131450,131450,232776,194430,169795,125978,161929,137274,137274,501484,204910,131450,169795,181091]
]

private def values (k i : Nat) := (samples.getD k #[]).getD (i%36) 0

private def initialTable : List Int := [0,1,6,15,28,57,98,179,304,521,894,1519,2576,4381,7434,12603,21380,36265,61486,104263,176808,299797,508338]

private theorem finite_base : ∀ i : Fin 36, base i = values 0 i := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem finite_steps : ∀ k : Fin 14, ∀ i : Fin 36,
    aggregate ((k.val+1)%2) i (values k) = values (k.val+1) i := by decide +kernel

private theorem values_checked (k : Nat) (hk : k≤14) : length k = values k := by
  induction k with
  | zero =>
    funext i
    have h := finite_base (⟨i%36,Nat.mod_lt _ (by decide)⟩ : Fin 36)
    simpa only [length,base,values,Nat.mod_mod] using h
  | succ k ih =>
    funext i
    rw [length,ih (by omega)]
    have h := finite_steps (⟨k,by omega⟩ : Fin 14) (⟨i%36,Nat.mod_lt _ (by decide)⟩ : Fin 36)
    simpa only [aggregate,cost,children,rule,values,Nat.mod_mod] using h

private def lin (a b c d e : Int) := 3*a+b-3*c-4*d+4*e

private theorem linear_sum (xs : List Nat) (a b c d e z : Nat → Nat)
    (h : ∀ i, (z i : Int)=lin (a i) (b i) (c i) (d i) (e i)) :
    ((xs.map z).sum : Int)=lin ((xs.map a).sum) ((xs.map b).sum)
      ((xs.map c).sum) ((xs.map d).sum) ((xs.map e).sum) := by
  induction xs with
  | nil => simp [lin]
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,Nat.cast_add]
    rw [h x,ih]
    unfold lin; ring

private theorem linear_step (p i : Nat) (a b c d e z : Nat → Nat)
    (h : ∀ j, (z j : Int)=lin (a j) (b j) (c j) (d j) (e j)) :
    (aggregate p i z : Int)=lin (aggregate p i a) (aggregate p i b)
      (aggregate p i c) (aggregate p i d) (aggregate p i e) := by
  simp only [aggregate,Nat.cast_add]
  rw [linear_sum _ _ _ _ _ _ _ h]
  unfold lin; ring

private def rel (k : Nat) := ∀ i,
    (length (k+10) i : Int) = lin (length (k+8) i) (length (k+6) i)
      (length (k+4) i) (length (k+2) i) (length k i)

private theorem numeric_relation : ∀ i : Fin 36, (values 14 i : Int) =
    lin (values 12 i) (values 10 i) (values 8 i) (values 6 i) (values 4 i) := by decide +kernel

private theorem initial_relation : rel 4 := by
  intro i
  change (length 14 i : Int)=lin (length 12 i) (length 10 i) (length 8 i) (length 6 i) (length 4 i)
  rw [values_checked 14 (by decide),values_checked 12 (by decide),values_checked 10 (by decide),
    values_checked 8 (by decide),values_checked 6 (by decide),values_checked 4 (by decide)]
  have h := numeric_relation (⟨i%36,Nat.mod_lt _ (by decide)⟩ : Fin 36)
  simpa only [values,Nat.mod_mod] using h

private theorem next_relation (k : Nat) (h : rel k) : rel (k+1) := by
  intro i
  change (aggregate ((k+11)%2) i (length (k+10)) : Int) =
    lin (aggregate ((k+9)%2) i (length (k+8))) (aggregate ((k+7)%2) i (length (k+6)))
      (aggregate ((k+5)%2) i (length (k+4))) (aggregate ((k+3)%2) i (length (k+2)))
      (aggregate ((k+1)%2) i (length k))
  rw [show (k+11)%2=(k+1)%2 by omega, show (k+9)%2=(k+1)%2 by omega,
      show (k+7)%2=(k+1)%2 by omega, show (k+5)%2=(k+1)%2 by omega,
      show (k+3)%2=(k+1)%2 by omega]
  exact linear_step _ _ _ _ _ _ _ _ h

private theorem all_relation (k : Nat) (h : 4≤k) : rel k := by
  induction k, h using Nat.le_induction with
  | base => exact initial_relation
  | succ k _ ih => exact next_relation k ih

private def tower (n : Nat) : Int := length (n-8) (rootIndex n)

private theorem tower_rec (n : Nat) (hn : 12≤n) :
    tower (n+10)=lin (tower (n+8)) (tower (n+6)) (tower (n+4)) (tower (n+2)) (tower n) := by
  obtain ⟨k,rfl⟩ : ∃ k, n=k+8 := ⟨n-8,by omega⟩
  have h := all_relation k (by omega) (rootIndex (k+8))
  have shrink (d : Nat) (hd : d%2=0) :
      tower (k+8+d) = length (k+d) (rootIndex (k+8)) := by
    unfold tower rootIndex
    rw [show k+8+d-8=k+d by omega,show (k+8+d)%2=(k+8)%2 by omega]
  rw [shrink 10 (by decide),shrink 8 (by decide),shrink 6 (by decide),
      shrink 4 (by decide),shrink 2 (by decide)]
  have last : tower (k+8) = length k (rootIndex (k+8)) := by
    unfold tower; rw [Nat.add_sub_cancel]
  rw [last]
  exact h

private theorem tower_prefix : ∀ k : Fin 14, (values k (rootIndex (k.val+8)) : Int) =
    initialTable.getD (k.val+8) 0 := by decide +kernel

private theorem f_prefix (f : Nat → Int)
    (initial : ∀ n<12, f n=([0,1,6,15,28,57,98,179,304,521,894,1519] : List Int).getD n 0)
    (rec : ∀ n>11, f n=f (n-1)+f (n-2)+f (n-3)-2*f (n-5))
    (n : Nat) (hn : n<22) : f n=initialTable.getD n 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n<12
    · rw [initial n small]
      interval_cases n <;> decide
    · rw [rec n (by omega),ih (n-1) (by omega) (by omega),ih (n-2) (by omega) (by omega),
          ih (n-3) (by omega) (by omega),ih (n-5) (by omega) (by omega)]
      interval_cases n <;> decide

private theorem f_rec (f : Nat → Int)
    (rec : ∀ n>11, f n=f (n-1)+f (n-2)+f (n-3)-2*f (n-5)) (n : Nat) (hn : 12≤n) :
    f (n+10)=lin (f (n+8)) (f (n+6)) (f (n+4)) (f (n+2)) (f n) := by
  have r (i : Nat) (hi : 12 ≤ i) : f (i+5)=f (i+4)+f (i+3)+f (i+2)-2*f i := by
    have h := rec (i+5) (by omega)
    simpa only [show i+5-1=i+4 by omega,show i+5-2=i+3 by omega,
      show i+5-3=i+2 by omega,show i+5-5=i by omega] using h
  unfold lin
  linear_combination r (n+5) (by omega) + r (n+4) (by omega) - r (n+3) (by omega) +
    r (n+2) (by omega) - 2*r n hn

/-- The length of the explicit policy equals any sequence with the proposed initial values
and recurrence, for every disk count at least eight. -/
theorem target (f : Nat → Int)
    (initial : ∀ n<12, f n=([0,1,6,15,28,57,98,179,304,521,894,1519] : List Int).getD n 0)
    (rec : ∀ n>11, f n=f (n-1)+f (n-2)+f (n-3)-2*f (n-5))
    (n : Nat) (hn : 8≤n) : (length (n-8) (rootIndex n) : Int)=f n := by
  change tower n=f n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n<22
    · obtain ⟨k,rfl⟩ : ∃ k,n=k+8 := ⟨n-8,by omega⟩
      unfold tower
      rw [Nat.add_sub_cancel,values_checked k (by omega),f_prefix f initial rec _ small]
      exact tower_prefix ⟨k,by omega⟩
    · obtain ⟨k,rfl⟩ : ∃ k,n=k+10 := ⟨n-10,by omega⟩
      rw [tower_rec k (by omega),f_rec f rec k (by omega),ih (k+8) (by omega) (by omega),
        ih (k+6) (by omega) (by omega),ih (k+4) (by omega) (by omega),
        ih (k+2) (by omega) (by omega),ih k (by omega) (by omega)]

#print axioms target
end HanoiPolicy
