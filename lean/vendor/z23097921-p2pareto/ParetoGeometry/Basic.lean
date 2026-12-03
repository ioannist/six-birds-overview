import Std

/-! Phase-0 finite input data. No finite-front or path theorem is asserted here. -/
namespace ParetoGeometry
universe u v

structure FiniteEnumeration (A : Type u) where
  values : List A
  nodup : values.Nodup
  covers : ∀ a : A, a ∈ values

structure SourceStamp where
  sourceId : Nat
  version : Nat
  deriving Repr, DecidableEq

inductive EvidenceGrade where
  | contractOnly
  | definitionWritten
  | helperWrittenUncompiled
  | mathematicalProof
  | exactFiniteReplay
  | importedProof
  | staticAudit
  | kernelChecked
  deriving Repr, DecidableEq

/-- Source stamps are identity metadata, not source truth or occurrence evidence. -/
structure ScopeStamp where
  packageId : Nat
  observerId : Nat
  policyId : Nat
  source : SourceStamp
  deriving Repr, DecidableEq

end ParetoGeometry
