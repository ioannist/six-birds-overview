import AuditSurvival.Realizer.Relation

/-! # Proof-bearing realization occurrences -/

namespace AuditSurvival
namespace Realizer

structure RealizerOccurrenceData where
  occurrenceId : String
  subject : String
  actor : ActorId
  implementation : String
  scopeId : ScopeId
  stage : String
  eventRef : String
  occurred : Bool
  inScope : Bool
  onKernel : Bool
  deriving Repr, DecidableEq

def RealizerOccurrenceData.Valid (data : RealizerOccurrenceData) : Prop :=
  data.occurrenceId ≠ "" ∧ data.subject ≠ "" ∧ data.actor ≠ "" ∧
  data.implementation ≠ "" ∧ data.scopeId ≠ "" ∧ data.stage ≠ "" ∧
  data.eventRef ≠ "" ∧ data.occurred = true ∧ data.inScope = true ∧
  data.onKernel = true

instance (data : RealizerOccurrenceData) : Decidable data.Valid := by
  unfold RealizerOccurrenceData.Valid
  infer_instance

structure RealizerOccurrenceWitness where
  data : RealizerOccurrenceData
  valid : data.Valid

end Realizer
end AuditSurvival
