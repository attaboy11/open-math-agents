import Std

namespace GridFive

/-- At most one adjacent sign change in the lexicographically ordered four-point packet. -/
def packet (a b c d : Bool) : Bool :=
  (a == b && b == c) || (a == b && c == d) || (b == c && c == d)

/-- Bits encode positive orientations for the ten increasing triples in lexicographic order. -/
def valid (p : Nat) : Bool :=
  packet (p.testBit 0) (p.testBit 1) (p.testBit 3) (p.testBit 6) &&
  packet (p.testBit 0) (p.testBit 2) (p.testBit 4) (p.testBit 7) &&
  packet (p.testBit 1) (p.testBit 2) (p.testBit 5) (p.testBit 8) &&
  packet (p.testBit 3) (p.testBit 4) (p.testBit 5) (p.testBit 9) &&
  packet (p.testBit 6) (p.testBit 7) (p.testBit 8) (p.testBit 9)

/-- Integer heights at horizontal coordinates 1,2,3. Endpoints 0 and 4 have height zero. -/
def witness : Nat → Int × Int × Int
  | 0 => (2, 3, 2)
  | 1 => (1, 3, 2)
  | 3 => (1, 3, 4)
  | 7 => (-1, 1, 1)
  | 11 => (1, 5, 8)
  | 15 => (-2, 1, 2)
  | 31 => (-4, -1, 1)
  | 63 => (-6, -3, -1)
  | 64 => (3, 3, 4)
  | 72 => (1, 1, 2)
  | 74 => (1, 1, 4)
  | 75 => (1, 3, 6)
  | 79 => (-1, 1, 4)
  | 95 => (-2, -1, 1)
  | 127 => (-8, -5, -1)
  | 192 => (2, 1, 1)
  | 200 => (2, 1, 2)
  | 202 => (2, 1, 7)
  | 216 => (1, -1, 1)
  | 218 => (1, -4, 4)
  | 222 => (-1, -3, 1)
  | 223 => (-1, -1, 1)
  | 254 => (-4, -9, -1)
  | 255 => (-4, -4, -1)
  | 448 => (4, 1, 1)
  | 456 => (7, 1, 2)
  | 472 => (4, -4, 1)
  | 504 => (1, -3, -1)
  | 508 => (-1, -9, -4)
  | 510 => (-1, -3, -1)
  | 511 => (-2, -3, -1)
  | 512 => (2, 3, 1)
  | 513 => (1, 3, 1)
  | 515 => (1, 9, 4)
  | 519 => (-3, 3, 1)
  | 551 => (-4, 1, -1)
  | 567 => (-7, -1, -2)
  | 575 => (-4, -1, -1)
  | 768 => (4, 3, 1)
  | 769 => (4, 9, 1)
  | 800 => (1, 1, -1)
  | 801 => (1, 3, -3)
  | 805 => (-1, 1, -4)
  | 807 => (-1, 1, -1)
  | 821 => (-2, -1, -7)
  | 823 => (-2, -1, -2)
  | 831 => (-2, -1, -1)
  | 896 => (8, 5, 1)
  | 928 => (2, 1, -2)
  | 944 => (1, -1, -4)
  | 948 => (-1, -3, -6)
  | 949 => (-1, -1, -4)
  | 951 => (-1, -1, -2)
  | 959 => (-4, -3, -4)
  | 960 => (6, 3, 1)
  | 992 => (4, 1, -1)
  | 1008 => (1, -1, -2)
  | 1012 => (-1, -5, -8)
  | 1016 => (1, -1, -1)
  | 1020 => (-1, -4, -4)
  | 1022 => (-1, -3, -2)
  | 1023 => (-3, -3, -2)
  | _ => (0, 0, 0)

def heights (w : Int × Int × Int) : Nat → Int
  | 1 => w.1
  | 2 => w.2.1
  | 3 => w.2.2
  | _ => 0

def area (w : Int × Int × Int) (i j k : Nat) : Int :=
  (Int.ofNat j - Int.ofNat i) * (heights w k - heights w i) -
  (Int.ofNat k - Int.ofNat i) * (heights w j - heights w i)

/-- A bit per positive area, in lexicographic order. -/
def code (w : Int × Int × Int) : Nat :=
  (if 0 < area w 0 1 2 then 1 else 0) +
  (if 0 < area w 0 1 3 then 2 else 0) +
  (if 0 < area w 0 1 4 then 4 else 0) +
  (if 0 < area w 0 2 3 then 8 else 0) +
  (if 0 < area w 0 2 4 then 16 else 0) +
  (if 0 < area w 0 3 4 then 32 else 0) +
  (if 0 < area w 1 2 3 then 64 else 0) +
  (if 0 < area w 1 2 4 then 128 else 0) +
  (if 0 < area w 1 3 4 then 256 else 0) +
  (if 0 < area w 2 3 4 then 512 else 0)

/-- Every area is nonzero, so an unset bit certifies strict negativity. -/
def nondegenerate (w : Int × Int × Int) : Bool :=
  (area w 0 1 2 != 0) &&
  (area w 0 1 3 != 0) &&
  (area w 0 1 4 != 0) &&
  (area w 0 2 3 != 0) &&
  (area w 0 2 4 != 0) &&
  (area w 0 3 4 != 0) &&
  (area w 1 2 3 != 0) &&
  (area w 1 2 4 != 0) &&
  (area w 1 3 4 != 0) &&
  (area w 2 3 4 != 0)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
private theorem all_sound : ∀ p : Fin 1024, valid p.val = true →
    code (witness p.val) = p.val ∧ nondegenerate (witness p.val) = true := by
  decide +kernel

theorem table_sound (p : Fin 1024) : valid p.val = true → code (witness p.val) = p.val :=
  fun h => (all_sound p h).1

theorem table_nondegenerate (p : Fin 1024) : valid p.val = true → nondegenerate (witness p.val) = true :=
  fun h => (all_sound p h).2

/-- The lexicographic index of an increasing triple, as used for the bits of a pattern. -/
def orientationAt (w : Int × Int × Int) (t : Fin 10) : Int :=
  match t.val with
  | 0 => area w 0 1 2
  | 1 => area w 0 1 3
  | 2 => area w 0 1 4
  | 3 => area w 0 2 3
  | 4 => area w 0 2 4
  | 5 => area w 0 3 4
  | 6 => area w 1 2 3
  | 7 => area w 1 2 4
  | 8 => area w 1 3 4
  | _ => area w 2 3 4

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
private theorem all_match : ∀ p : Fin 1024, valid p.val = true → ∀ t : Fin 10,
    if p.val.testBit t.val then 0 < orientationAt (witness p.val) t
    else orientationAt (witness p.val) t < 0 := by
  decide +kernel

/-- One integer height vector realizes every strict sign in the prescribed pattern. -/
theorem integer_realization (p : Fin 1024) (h : valid p.val = true) :
    ∃ w : Int × Int × Int, ∀ t : Fin 10,
      if p.val.testBit t.val then 0 < orientationAt w t else orientationAt w t < 0 :=
  ⟨witness p.val, all_match p h⟩

def encode (s : Fin 10 → Bool) : Fin 1024 :=
  ⟨(BitVec.ofBoolListLE (List.ofFn s)).toNat, by
    simpa using (BitVec.ofBoolListLE (List.ofFn s)).isLt⟩

theorem encode_testBit (s : Fin 10 → Bool) (i : Fin 10) : (encode s).val.testBit i.val = s i := by
  unfold encode
  rw [BitVec.testBit_toNat, BitVec.getLsbD_ofBoolListLE]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp), Option.getD_some, List.getElem_ofFn]

theorem encode_testBit_nat (s : Fin 10 → Bool) (i : Nat) (hi : i < 10) :
    (encode s).val.testBit i = s ⟨i, hi⟩ := encode_testBit s ⟨i, hi⟩

theorem realize_packets (s : Fin 10 → Bool)
    (h₀ : packet (s 0) (s 1) (s 3) (s 6) = true)
    (h₁ : packet (s 0) (s 2) (s 4) (s 7) = true)
    (h₂ : packet (s 1) (s 2) (s 5) (s 8) = true)
    (h₃ : packet (s 3) (s 4) (s 5) (s 9) = true)
    (h₄ : packet (s 6) (s 7) (s 8) (s 9) = true) :
    ∃ w : Int × Int × Int, ∀ t : Fin 10,
      if s t then 0 < orientationAt w t else orientationAt w t < 0 := by
  have h : valid (encode s).val = true := by
    simp only [valid, encode_testBit_nat, Nat.reduceLT, Bool.and_eq_true]
    exact ⟨⟨⟨⟨h₀, h₁⟩, h₂⟩, h₃⟩, h₄⟩
  obtain ⟨w, hw⟩ := integer_realization (encode s) h
  exact ⟨w, fun i => by simpa only [encode_testBit] using hw i⟩

#print axioms realize_packets

#print axioms integer_realization

#print axioms table_sound
#print axioms table_nondegenerate

end GridFive
