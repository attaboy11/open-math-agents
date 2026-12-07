import BooleanLevelEquiv

/-! A canonical run encoding of arbitrary lists, separating exactly the entries equal
to one. All nonunit values are retained, including zero for generality. -/
namespace OrderedPartition.Gaps

abbrev Nonunit := {a : ℕ // a ≠ 1}

inductive Code where
  | last (units : ℕ)
  | step (units : ℕ) (b : Nonunit) (tail : Code)
  deriving DecidableEq

inductive Shape where
  | last (occupied : Bool)
  | step (occupied : Bool) (b : Nonunit) (tail : Shape)
  deriving DecidableEq

def Code.addHead (k : ℕ) : Code → Code
  | .last n => .last (k+n)
  | .step n b c => .step (k+n) b c

@[simp] theorem Code.addHead_zero (c : Code) : c.addHead 0 = c := by cases c <;> simp [Code.addHead]
theorem Code.addHeads (j k : ℕ) (c : Code) : (c.addHead k).addHead j = c.addHead (j+k) := by
  cases c <;> simp [Code.addHead,Nat.add_assoc]

def encode : List ℕ → Code
  | [] => .last 0
  | a::l => if h : a=1 then (encode l).addHead 1 else .step 0 ⟨a,h⟩ (encode l)

def decode : Code → List ℕ
  | .last n => List.replicate n 1
  | .step n b c => List.replicate n 1 ++ b.val :: decode c

theorem decode_addHead (k : ℕ) (c : Code) :
    decode (c.addHead k) = List.replicate k 1 ++ decode c := by
  cases c <;> simp only [decode,Code.addHead,List.replicate_add,List.append_assoc]

@[simp] theorem decode_encode (L : List ℕ) : decode (encode L) = L := by
  induction L with
  | nil => rfl
  | cons a l ih =>
    by_cases h : a=1
    · subst a; simp [encode,decode_addHead,ih]
    · simp [encode,h,decode,ih]

theorem encode_replicate (n : ℕ) (l : List ℕ) :
    encode (List.replicate n 1 ++ l) = (encode l).addHead n := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.replicate_succ,List.cons_append,encode,reduceDIte,ih, Code.addHeads,Nat.one_add]

@[simp] theorem encode_decode (c : Code) : encode (decode c) = c := by
  induction c with
  | last n =>
    have h := encode_replicate n []
    simpa [decode,encode,Code.addHead] using h
  | step n b c ih =>
    rw [decode,encode_replicate]
    simp [encode,b.property,ih,Code.addHead]

def occupied (n : ℕ) := decide (0<n)

def shape : Code → Shape
  | .last n => .last (occupied n)
  | .step n b c => .step (occupied n) b (shape c)

def positiveRuns : Code → List ℕ
  | .last n => if n=0 then [] else [n]
  | .step n _ c => if n=0 then positiveRuns c else n::positiveRuns c

def gaps : Shape → ℕ
  | .last t => if t then 1 else 0
  | .step t _ s => (if t then 1 else 0) + gaps s

def solids : Shape → ℕ
  | .last _ => 0
  | .step _ _ s => 1+solids s

def solidSum : Shape → ℕ
  | .last _ => 0
  | .step _ b s => b.val+solidSum s

theorem runs_pos (c : Code) : ∀ n ∈ positiveRuns c, 0 < n := by
  induction c with
  | last n => cases n <;> simp [positiveRuns]
  | step n b c ih => cases n <;> simpa [positiveRuns] using ih

theorem runs_length (c : Code) : (positiveRuns c).length = gaps (shape c) := by
  induction c with
  | last n => cases n <;> simp [positiveRuns,gaps,shape,occupied]
  | step n b c ih => cases n <;> simp [positiveRuns,gaps,shape,occupied,ih,Nat.add_comm]

theorem decode_length (c : Code) : (decode c).length = (positiveRuns c).sum + solids (shape c) := by
  induction c with
  | last n => cases n <;> simp [decode,positiveRuns,shape,solids]
  | step n b c ih => cases n <;> simp [decode,positiveRuns,shape,solids,ih] <;> omega

theorem decode_sum (c : Code) : (decode c).sum = (positiveRuns c).sum + solidSum (shape c) := by
  induction c with
  | last n => cases n <;> simp [decode,positiveRuns,shape,solidSum]
  | step n b c ih => cases n <;> simp [decode,positiveRuns,shape,solidSum,ih] <;> omega

end OrderedPartition.Gaps
