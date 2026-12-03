import TypedWhy.Horn
import TypedWhy.Paths
namespace TypedWhy
universe u v w

/-- Evidence goals are not a single linear scale. -/
inductive EvidenceKind where
  | pointOutput | programAgreement | derivation | modalClassification
  | modelCoverage | interpretedBridge | occurrence | publicCredit
  deriving DecidableEq, Repr

structure ExecutionModel (I : Type u) (O : Type v) where
  Code : Type w
  Trace : Type w
  eval : Code → I → Option (O × Trace)

structure PointEvidence {I : Type u} {O : Type v} (E : ExecutionModel I O)
    (p : E.Code) (input : I) (output : O) where
  trace : E.Trace
  evaluates : E.eval p input = some (output, trace)

structure ProgramEvidence {I : Type u} {O : Type v} (E : ExecutionModel I O)
    (p : E.Code) (inputs : List I) (target : I → O) where
  traces : I → E.Trace
  agrees : ∀ x, x ∈ inputs → E.eval p x = some (target x, traces x)

/-- Only a coverage adapter may turn this list-relative evidence into a
whole-scope universal conclusion. P7 public credit has no local replacement. -/
inductive ObligationKind where
  | scopeCoverage | modelNonempty | sourceAvailability | targetSufficiency
  | proofCheck | programCheck | routeCoverage | sourceBridge | occurrence
  | declaredNumericBudget
  deriving DecidableEq, Repr

inductive ResidualTag where
  | resolved | bounded | exposedModulus | requiresBridge
  | unchecked | blocked | outsideScope
  deriving DecidableEq, Repr

/-- Tag vocabulary only. A tag is not a certificate of its associated claim. -/
structure ResidualRequest where
  obligationId : Nat
  context : ContextKey
  kind : ObligationKind
  requestedEvidence : EvidenceKind
  deriving DecidableEq, Repr

end TypedWhy
