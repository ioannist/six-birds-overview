import AuditSurvival.Realizer.Occurrence

/-! # Realizer-inventory completeness status -/

namespace AuditSurvival
namespace Realizer

/-- Phase 5 stores the status and named witness.  Phase 6 proves semantic
sufficiency for a declared finite role universe. -/
inductive RealizerCompletenessStatus where
  | notClaimed
  | certifiedComplete (certificateId : String) (declaredRoles : List RealizerRole)
  | certifiedIncomplete (witnessId : String) (missingRole : RealizerRole)
  deriving Repr, DecidableEq

namespace RealizerCompletenessStatus

def ClaimsComplete : RealizerCompletenessStatus → Prop
  | .certifiedComplete _ _ => True
  | _ => False

def HasNamedWitness : RealizerCompletenessStatus → Prop
  | .notClaimed => True
  | .certifiedComplete witness _ => witness ≠ ""
  | .certifiedIncomplete witness _ => witness ≠ ""

instance (status : RealizerCompletenessStatus) : Decidable status.ClaimsComplete := by
  cases status with
  | notClaimed => exact isFalse id
  | certifiedComplete _ _ => exact isTrue trivial
  | certifiedIncomplete _ _ => exact isFalse id

instance (status : RealizerCompletenessStatus) : Decidable status.HasNamedWitness := by
  cases status <;> simp [HasNamedWitness] <;> infer_instance

end RealizerCompletenessStatus
end Realizer
end AuditSurvival
