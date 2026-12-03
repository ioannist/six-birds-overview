import B3.Packages
import B3.GrowingInterface
import Lean.Elab.Tactic.Omega

/-! B3-T3. Independent oldest-first vectors: snoc adds a NEW last port.
This is not the newest-first host representation. -/
namespace B3.Ports

inductive Vec : Nat → Type where
  | nil : Vec 0
  | snoc {n : Nat} (old : Vec n) (bit : Bool) : Vec (n+1)

def read : {n : Nat} → Vec n → Fin n → Bool
  | 0, .nil, i => Fin.elim0 i
  | n+1, .snoc x b, i => if h : i.val < n then read x ⟨i.val,h⟩ else b

def flip : {n : Nat} → Vec n → Fin n → Vec n
  | 0, .nil, i => Fin.elim0 i
  | n+1, .snoc x b, i =>
      if h : i.val < n then .snoc (flip x ⟨i.val,h⟩) b else .snoc x (!b)

def truncate : Vec (n+1) → Vec n
  | .snoc x _ => x

def old (i : Fin n) : Fin (n+1) := ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
def last (n : Nat) : Fin (n+1) := ⟨n, Nat.lt_succ_self n⟩

def zeros : (n : Nat) → Vec n
  | 0 => .nil
  | n+1 => .snoc (zeros n) false

theorem read_old (x : Vec n) (b : Bool) (i : Fin n) :
    read (.snoc x b) (old i) = read x i := by simp [read, old, i.isLt]

theorem read_last (x : Vec n) (b : Bool) :
    read (.snoc x b) (last n) = b := by simp [read, last]

theorem flip_old (x : Vec n) (b : Bool) (i : Fin n) :
    flip (.snoc x b) (old i) = .snoc (flip x i) b := by simp [flip, old, i.isLt]

theorem flip_last (x : Vec n) (b : Bool) :
    flip (.snoc x b) (last n) = .snoc x (!b) := by simp [flip, last]

theorem truncate_install (x : Vec n) (b : Bool) : truncate (.snoc x b) = x := rfl

/-- No function of the complete old state recovers the new last bit on all
extensions. This is a split-pair proof, not a capacity theorem about all hosts. -/
theorem B3_T3_new_port_not_old (n : Nat) :
    ¬ ∃ f : Vec n → Bool, ∀ y : Vec (n+1), f (truncate y) = read y (last n) := by
  rintro ⟨f,h⟩
  have hf := h (.snoc (zeros n) false)
  have ht := h (.snoc (zeros n) true)
  simp only [truncate, read_last] at hf ht
  have : (false : Bool) = true := hf.symm.trans ht
  cases this

/-- The snoc representation is exactly a finite Boolean vector. -/
def tabulate : (n : Nat) → (Fin n → Bool) → Vec n
  | 0, _ => .nil
  | n+1, f => .snoc (tabulate n (fun i => f (old i))) (f (last n))

theorem read_tabulate (n : Nat) (f : Fin n → Bool) (i : Fin n) :
    read (tabulate n f) i = f i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    by_cases h : i.val < n
    · simp only [tabulate, read, h, dif_pos]
      simpa [old] using ih (fun j => f (old j)) ⟨i.val,h⟩
    · have hv : i.val = n := by omega
      have hi : i = last n := Fin.ext (by simpa [last] using hv)
      subst i
      simp [tabulate, read_last]

theorem tabulate_read (x : Vec n) : tabulate n (read x) = x := by
  induction x with
  | nil => rfl
  | snoc x b ih => simpa [tabulate, read_old, read_last] using congrArg (fun z => Vec.snoc z b) ih

abbrev Output := Growing.Output

/-- The b in this resolved rewrite is an actually acquired answer in Acquisition,
not a user-supplied prediction or an illicit future-dependent initializer. -/
def family : Typed.Family Nat (Nat × Bool) Output where
  State := Vec
  Command := Fin
  Port := Fin
  Value := fun _ _ => Bool
  step := fun _ i x => some (flip x i)
  read := fun _ i x => read x i
  emit := fun _ _ b => .bit b
  ack := .ack
  source := Prod.fst
  target := fun r => r.1+1
  transfer := fun r x => some (.snoc x r.2)
  rewriteOutput := fun r => .installed r.1

/-- Complete retention data for EACH actual bit installation. -/
def B3_T3_retains (n : Nat) (b : Bool) : Typed.Retains family (n,b) where
  lift := fun x => .snoc x b
  executes := fun _ => rfl
  command := old
  port := old
  operation := by intro i x; simp [family, flip_old]
  value := fun _ v => v
  observation := by intro i x; exact (read_old x b i).symm
  emission := fun _ _ => rfl

theorem typed_install (x : Vec n) (b : Bool) :
    Typed.dispatch family (.rewrite (n,b)) ⟨n,x⟩ =
      .ok ⟨n+1,.snoc x b⟩ (.installed n) := by
  simp [Typed.dispatch, family]

theorem typed_read (x : Vec n) (i : Fin n) :
    Typed.dispatch family (.observe n i) ⟨n,x⟩ = .ok ⟨n,x⟩ (.bit (read x i)) := by
  simp [Typed.dispatch, family]

theorem typed_flip (x : Vec n) (i : Fin n) :
    Typed.dispatch family (.command n i) ⟨n,x⟩ = .ok ⟨n,flip x i⟩ .ack := by
  simp [Typed.dispatch, family]

def flips (x : Vec n) : List (Fin n) → Vec n
  | [] => x
  | i::is => flips (flip x i) is

theorem old_words (x : Vec n) (b : Bool) (w : List (Fin n)) :
    flips (.snoc x b) (w.map old) = .snoc (flips x w) b := by
  induction w generalizing x with
  | nil => rfl
  | cons i is ih => simpa [flips, flip_old] using ih (flip x i)

inductive OldExpr (n : Nat) where
  | constant (b : Bool)
  | after (word : List (Fin n)) (port : Fin n)
  | neg (e : OldExpr n)
  | conj (e f : OldExpr n)

def oldEval (x : Vec n) : OldExpr n → Bool
  | .constant b => b
  | .after w i => read (flips x w) i
  | .neg e => !(oldEval x e)
  | .conj e f => oldEval x e && oldEval x f

def liftedEval (y : Vec (n+1)) : OldExpr n → Bool
  | .constant b => b
  | .after w i => read (flips y (w.map old)) (old i)
  | .neg e => !(liftedEval y e)
  | .conj e f => liftedEval y e && liftedEval y f

theorem B3_T3_old_language (x : Vec n) (b : Bool) (e : OldExpr n) :
    liftedEval (.snoc x b) e = oldEval x e := by
  induction e with
  | constant v => rfl
  | after w i => simp [liftedEval, oldEval, old_words, read_old]
  | neg e ih => simp [liftedEval, oldEval, ih]
  | conj e f ih jh => simp [liftedEval, oldEval, ih, jh]

theorem new_source_blind (x : Vec n) (e : OldExpr n) :
    liftedEval (.snoc x false) e = liftedEval (.snoc x true) e := by
  rw [B3_T3_old_language, B3_T3_old_language]

end B3.Ports
