import ResourceAccessibility.Language.Model

namespace ResourceAccessibility.Language.DecisionTree

inductive Tree (Var Output : Type) where
  | leaf (value : Output)
  | query (var : Var) (onFalse onTrue : Tree Var Output)
  deriving Repr

namespace Tree

variable {Var Output : Type}

def eval (read : Var → Bool) : Tree Var Output → Output
  | leaf value => value
  | query var onFalse onTrue =>
      if read var then eval read onTrue else eval read onFalse

def trace (read : Var → Bool) : Tree Var Output → List Var
  | leaf _ => []
  | query var onFalse onTrue =>
      var :: if read var then trace read onTrue else trace read onFalse

def size : Tree Var Output → Nat
  | leaf _ => 1
  | query _ onFalse onTrue => 1 + size onFalse + size onTrue

def depth : Tree Var Output → Nat
  | leaf _ => 0
  | query _ onFalse onTrue => 1 + Nat.max (depth onFalse) (depth onTrue)

end Tree

inductive Bit2 where
  | first
  | second
  deriving Repr, DecidableEq, BEq

abbrev Input2 := Bool × Bool

def read2 (x : Input2) : Bit2 → Bool
  | .first => x.1
  | .second => x.2

/-- A complete two-bit decision tree obtained by Shannon expansion. -/
def ofBool2Function (f : Input2 → Bool) : Tree Bit2 Bool :=
  .query .first
    (.query .second (.leaf (f (false, false))) (.leaf (f (false, true))))
    (.query .second (.leaf (f (true, false))) (.leaf (f (true, true))))

theorem eval_ofBool2Function (f : Input2 → Bool) (x : Input2) :
    Tree.eval (read2 x) (ofBool2Function f) = f x := by
  rcases x with ⟨a, b⟩
  cases a <;> cases b <;> rfl

theorem size_ofBool2Function (f : Input2 → Bool) :
    Tree.size (ofBool2Function f) = 7 := by
  rfl

theorem depth_ofBool2Function (f : Input2 → Bool) :
    Tree.depth (ofBool2Function f) = 2 := by
  rfl

/-- The short-circuit five-node AND tree. -/
def andTree : Tree Bit2 Bool :=
  .query .first (.leaf false)
    (.query .second (.leaf false) (.leaf true))

theorem andTree_correct (x : Input2) :
    Tree.eval (read2 x) andTree = (x.1 && x.2) := by
  rcases x with ⟨a, b⟩
  cases a <;> cases b <;> rfl

theorem andTree_size : Tree.size andTree = 5 := by rfl

theorem andTree_depth : Tree.depth andTree = 2 := by rfl

/-- An actual evaluator whose trace is the ordered list of queried variables. -/
def model : ExecutableModel Input2 Bool Unit where
  Code := Tree Bit2 Bool
  Trace := EvaluationTrace Bit2
  eval := fun _ tree x => some (Tree.eval (read2 x) tree, ⟨Tree.trace (read2 x) tree⟩)
  codeSize := Tree.size
  onlineTime := fun tr => tr.events.length
  workspace := fun tr => tr.events.length
  inputQueries := fun tr => tr.events.length
  oracleQueries := fun _ => 0
  protocolRounds := fun tr => tr.events.length
  setupTime := fun _ => 0
  storage := Tree.size
  maintenance := fun _ => 0

/-- Every Boolean function of two input bits has a concrete decision-tree code. -/
theorem bool2_functionally_complete (f : Input2 → Bool) :
    ∃ code : model.Code, ∀ x, Tree.eval (read2 x) code = f x := by
  exact ⟨ofBool2Function f, eval_ofBool2Function f⟩

end ResourceAccessibility.Language.DecisionTree
