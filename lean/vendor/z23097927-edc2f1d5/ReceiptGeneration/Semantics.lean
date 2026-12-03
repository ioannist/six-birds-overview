import ReceiptGeneration.Doctrine

/-! Ordinary finite mathematical objects. Tests retain input/output relations;
request formation and successful discharge are separate. -/
namespace ReceiptGeneration.Semantic

structure MapTable (n m : Nat) where
  «at» : Fin n → Fin m

structure RelationTable (n m : Nat) where
  «at» : Fin n → Fin m → Bool

def identity (n : Nat) : MapTable n n := ⟨fun x => x⟩
def compose {n m k : Nat} (f : MapTable n m) (g : MapTable m k) : MapTable n k :=
  ⟨fun x => g.«at» (f.«at» x)⟩
def graph {n m : Nat} (f : MapTable n m) : RelationTable n m :=
  ⟨fun x y => decide (f.«at» x = y)⟩
def kernel {n m : Nat} (f : MapTable n m) : RelationTable n n :=
  ⟨fun x y => decide (f.«at» x = f.«at» y)⟩
def reached {n m : Nat} (f : MapTable n m) (y : Fin m) : Bool :=
  (List.finRange n).any (fun x => decide (f.«at» x = y))
def converse {n m : Nat} (r : RelationTable n m) : RelationTable m n :=
  ⟨fun y x => r.«at» x y⟩
def meet {n m : Nat} (r s : RelationTable n m) : RelationTable n m :=
  ⟨fun x y => r.«at» x y && s.«at» x y⟩
def relCompose {n m k : Nat} (r : RelationTable n m) (s : RelationTable m k) :
    RelationTable n k :=
  ⟨fun x z => (List.finRange m).any (fun y => r.«at» x y && s.«at» y z)⟩

theorem compose_evaluates {n m k : Nat} (f : MapTable n m) (g : MapTable m k) (x : Fin n) :
    (compose f g).«at» x = g.«at» (f.«at» x) := rfl

theorem graph_evaluates {n m : Nat} (f : MapTable n m) (x : Fin n) (y : Fin m) :
    (graph f).«at» x y = true ↔ f.«at» x = y := by simp [graph]

theorem kernel_evaluates {n m : Nat} (f : MapTable n m) (x y : Fin n) :
    (kernel f).«at» x y = true ↔ f.«at» x = f.«at» y := by simp [kernel]

theorem reached_evaluates {n m : Nat} (f : MapTable n m) (y : Fin m) :
    reached f y = true ↔ ∃ x, f.«at» x = y := by simp [reached]

theorem relCompose_evaluates {n m k : Nat} (r : RelationTable n m)
    (s : RelationTable m k) (x : Fin n) (z : Fin k) :
    (relCompose r s).«at» x z = true ↔ ∃ y, r.«at» x y = true ∧ s.«at» y z = true := by
  simp [relCompose]

/-- Requests store the data they ask about, not just a success bit. Formula
syntax is unbounded; finite instance manifests name their exact finite slice. -/
inductive Request where
  | equal (n m : Nat) (f g : MapTable n m)
  | eachExists (n m : Nat) (r : RelationTable n m)
  | eachForall (n m : Nat) (r : RelationTable n m)
  | balance (n : Nat) (f : MapTable n n) (energy : Fin n → Int)
  | conjunction (p q : Request)

def Request.truth : Request → Prop
  | .equal _ _ f g => ∀ x, f.«at» x = g.«at» x
  | .eachExists _ _ r => ∀ x, ∃ y, r.«at» x y = true
  | .eachForall _ _ r => ∀ x y, r.«at» x y = true
  | .balance _ f energy => ∀ x, energy (f.«at» x) = energy x
  | .conjunction p q => p.truth ∧ q.truth

def Request.eval : Request → Bool
  | .equal n _ f g => (List.finRange n).all (fun x => decide (f.«at» x = g.«at» x))
  | .eachExists n m r => (List.finRange n).all (fun x =>
      (List.finRange m).any (fun y => r.«at» x y))
  | .eachForall n m r => (List.finRange n).all (fun x =>
      (List.finRange m).all (fun y => r.«at» x y))
  | .balance n f energy => (List.finRange n).all (fun x => decide (energy (f.«at» x) = energy x))
  | .conjunction p q => p.eval && q.eval

theorem Request.eval_correct (p : Request) : p.eval = true ↔ p.truth := by
  induction p with
  | equal n m f g => simp [Request.eval, Request.truth]
  | eachExists n m r => simp [Request.eval, Request.truth]
  | eachForall n m r => simp [Request.eval, Request.truth]
  | balance n f energy => simp [Request.eval, Request.truth]
  | conjunction p q ihp ihq => simp [Request.eval, Request.truth, ihp, ihq]

/-- A false result is valid checking evidence, not a successful task. -/
structure Checked (p : Request) where
  answer : Bool
  evaluated : answer = p.eval

def Request.check (p : Request) : Checked p := ⟨p.eval,rfl⟩

theorem checked_success (p : Request) (c : Checked p) : c.answer = true ↔ p.truth := by
  rw [c.evaluated]
  exact p.eval_correct

def witnesses {n m : Nat} (r : RelationTable n m) (x : Fin n) : List (Fin m) :=
  (List.finRange m).filter (fun y => r.«at» x y)
def refutations {n m : Nat} (r : RelationTable n m) (x : Fin n) : List (Fin m) :=
  (List.finRange m).filter (fun y => !(r.«at» x y))

theorem mem_witnesses {n m : Nat} (r : RelationTable n m) (x : Fin n) (y : Fin m) :
    y ∈ witnesses r x ↔ r.«at» x y = true := by simp [witnesses]

theorem mem_refutations {n m : Nat} (r : RelationTable n m) (x : Fin n) (y : Fin m) :
    y ∈ refutations r x ↔ r.«at» x y = false := by simp [refutations]

/-- No primitive bird tags occur in raw mathematical objects. -/
inductive Object where
  | carrier (n : Nat)
  | function (n m : Nat) (f : MapTable n m)
  | relation (n m : Nat) (r : RelationTable n m)
  | predicate (n : Nat) (p : Fin n → Bool)
  | request (p : Request)
  | checked (p : Request) (result : Checked p)

/-- Ordinary paths have an actual common endpoint, not a Cartesian product of
marginal costs or labels. -/
inductive Path {S : Type} (E : S → S → Type) : S → S → Type where
  | nil (s : S) : Path E s s
  | cons {s t u : S} (e : E s t) (p : Path E t u) : Path E s u

def Path.append {S : Type} {E : S → S → Type} {s t u : S} :
    Path E s t → Path E t u → Path E s u
  | .nil _, q => q
  | .cons e p, q => .cons e (append p q)

theorem Path.append_assoc {S : Type} {E : S → S → Type} {s t u v : S}
    (p : Path E s t) (q : Path E t u) (r : Path E u v) :
    (p.append q).append r = p.append (q.append r) := by
  induction p with
  | nil _ => rfl
  | cons e p ih => exact congrArg (Path.cons e) (ih q)

end ReceiptGeneration.Semantic
