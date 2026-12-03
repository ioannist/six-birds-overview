import ResourceAccessibility.Oracle.Basic

namespace ResourceAccessibility.Oracle.DecisionTree

inductive Event (InputVar Query : Type) where
  | input (var : InputVar)
  | oracle (query : Query)
  deriving Repr

inductive Tree (InputVar Query Output : Type) where
  | leaf (value : Output)
  | inputQuery (var : InputVar)
      (onFalse onTrue : Tree InputVar Query Output)
  | oracleQuery (query : Query)
      (onFalse onTrue : Tree InputVar Query Output)
  deriving Repr

namespace Tree

variable {InputVar Query Output : Type}

def eval (read : InputVar → Bool) (oracle : Query → Bool) :
    Tree InputVar Query Output → Output
  | .leaf value => value
  | .inputQuery var onFalse onTrue =>
      if read var then eval read oracle onTrue else eval read oracle onFalse
  | .oracleQuery query onFalse onTrue =>
      if oracle query then eval read oracle onTrue else eval read oracle onFalse

def trace (read : InputVar → Bool) (oracle : Query → Bool) :
    Tree InputVar Query Output → List (Event InputVar Query)
  | .leaf _ => []
  | .inputQuery var onFalse onTrue =>
      .input var :: if read var then trace read oracle onTrue else trace read oracle onFalse
  | .oracleQuery query onFalse onTrue =>
      .oracle query :: if oracle query then trace read oracle onTrue else trace read oracle onFalse

def oracleCount : List (Event InputVar Query) → Nat
  | [] => 0
  | .input _ :: rest => oracleCount rest
  | .oracle _ :: rest => 1 + oracleCount rest

def inputCount : List (Event InputVar Query) → Nat
  | [] => 0
  | .input _ :: rest => 1 + inputCount rest
  | .oracle _ :: rest => inputCount rest

def size : Tree InputVar Query Output → Nat
  | .leaf _ => 1
  | .inputQuery _ l r => 1 + size l + size r
  | .oracleQuery _ l r => 1 + size l + size r

def depth : Tree InputVar Query Output → Nat
  | .leaf _ => 0
  | .inputQuery _ l r => 1 + Nat.max (depth l) (depth r)
  | .oracleQuery _ l r => 1 + Nat.max (depth l) (depth r)

end Tree

/-- Actual adaptive oracle evaluator. -/
def model {Input InputVar Query Output : Type}
    (read : Input → InputVar → Bool) :
    Language.ExecutableModel Input Output (Query → Bool) where
  Code := Tree InputVar Query Output
  Trace := Language.EvaluationTrace (Event InputVar Query)
  eval := fun oracle code input =>
    some (Tree.eval (read input) oracle code,
      ⟨Tree.trace (read input) oracle code⟩)
  codeSize := Tree.size
  onlineTime := fun tr => tr.events.length
  workspace := fun tr => tr.events.length
  inputQueries := fun tr => Tree.inputCount tr.events
  oracleQueries := fun tr => Tree.oracleCount tr.events
  protocolRounds := fun tr => tr.events.length
  setupTime := fun _ => 0
  storage := Tree.size
  maintenance := fun _ => 0

/-- Adaptive accessibility under a uniform oracle-query bound. -/
def AdaptiveAccessibleAt {Input InputVar Query Output : Type}
    (read : Input → InputVar → Bool) (oracle : Query → Bool)
    (target : Input → Output) (bound : Nat) : Prop :=
  ∃ code : (model read).Code,
    (∀ x, Tree.eval (read x) oracle code = target x) ∧
    (∀ x, Tree.oracleCount (Tree.trace (read x) oracle code) ≤ bound)

/-- Query budget monotonicity for the actual adaptive language. -/
theorem adaptiveAccessible_mono {Input InputVar Query Output : Type}
    {read : Input → InputVar → Bool} {oracle : Query → Bool}
    {target : Input → Output} {b c : Nat}
    (h : AdaptiveAccessibleAt read oracle target b) (hbc : b ≤ c) :
    AdaptiveAccessibleAt read oracle target c := by
  rcases h with ⟨code, hCorrect, hBound⟩
  exact ⟨code, hCorrect, fun x => Nat.le_trans (hBound x) hbc⟩

end ResourceAccessibility.Oracle.DecisionTree
