import ResourceAccessibility.Basic

namespace ResourceAccessibility.Language

/-- A finite ordered trace emitted by an evaluator.  The event type is model-specific. -/
structure EvaluationTrace (Event : Type) where
  events : List Event
  deriving Repr, DecidableEq, BEq

/-- A finite executable model with an actual partial evaluator and explicit
resource-accounting functions.  Costs are attached to code or to emitted traces;
they are not inferred from semantics alone. -/
structure ExecutableModel (Input Output Oracle : Type) where
  Code : Type
  Trace : Type
  eval : Oracle → Code → Input → Option (Output × Trace)
  codeSize : Code → Nat
  onlineTime : Trace → Nat
  workspace : Trace → Nat
  inputQueries : Trace → Nat
  oracleQueries : Trace → Nat
  protocolRounds : Trace → Nat
  setupTime : Code → Nat
  storage : Code → Nat
  maintenance : Code → Nat

namespace ExecutableModel

variable {Input Output Oracle : Type}

/-- One input halts when the evaluator returns an output and a trace. -/
def Halts (M : ExecutableModel Input Output Oracle) (o : Oracle)
    (p : M.Code) (x : Input) : Prop :=
  ∃ y tr, M.eval o p x = some (y, tr)

/-- A chosen total denotation, including one actual trace for each input. -/
structure ProgramDenotation (M : ExecutableModel Input Output Oracle)
    (o : Oracle) (p : M.Code) where
  function : Input → Output
  trace : Input → M.Trace
  evaluates : ∀ x, M.eval o p x = some (function x, trace x)

/-- The operational profile of one recorded execution.  Verification time is
zero here because verification is a separate Phase-3 operation. -/
def traceProfile (M : ExecutableModel Input Output Oracle)
    (p : M.Code) (tr : M.Trace) : ResourceProfile where
  descriptionSize := M.codeSize p
  onlineTime := M.onlineTime tr
  workspace := M.workspace tr
  inputQueries := M.inputQueries tr
  oracleQueries := M.oracleQueries tr
  setupTime := M.setupTime p
  storage := M.storage p
  verificationTime := 0
  maintenance := M.maintenance p
  protocolRounds := M.protocolRounds tr

/-- A uniform finite bound on every chosen run of one total denotation. -/
structure ProgramResourceBound (M : ExecutableModel Input Output Oracle)
    (o : Oracle) (p : M.Code) (d : ProgramDenotation M o p) where
  profile : ResourceProfile
  covers : ∀ x, M.traceProfile p (d.trace x) ≤ profile

end ExecutableModel

/-- Phase-0 encoding carrier.  Phase 1 uses executable models whose input and
output types are already the encoded types; later phases add richer adapters. -/
structure EncodingPackage (Source Public Output Cert : Type) where
  encodePublic : Public → Source
  encodeOutput : Output → Source
  encodeCertificate : Cert → Source

end ResourceAccessibility.Language
