import Std

/-!
Phase-0 configuration data only. No mathematical generation, recognition,
rank, or public-credit theorem is asserted here. The later semantic carrier
must not be a legacy six-role enumeration.
-/
namespace ReceiptGeneration

def contractVersion : String := "0.1.0"

structure SourceRef where
  sourceId : Nat
  version : Nat
  deriving DecidableEq, Repr

inductive ContractDisposition where
  | frozenTarget
  | provedAtDeclaredScope
  | refutedAtDeclaredScope
  | unresolved
  deriving DecidableEq, Repr

structure CheckpointGrade where
  completedPhase : Nat
  mathematicalResultsClaimed : List String
  localKernelBuildExecuted : Bool
  localAxiomQueriesExecuted : Bool
  deriving Repr

def phaseZeroGrade : CheckpointGrade :=
  { completedPhase := 0
    mathematicalResultsClaimed := []
    localKernelBuildExecuted := false
    localAxiomQueriesExecuted := false }

end ReceiptGeneration
