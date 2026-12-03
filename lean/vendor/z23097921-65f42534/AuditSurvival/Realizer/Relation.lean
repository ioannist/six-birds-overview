import AuditSurvival.Realizer.Entry

/-!
# Proof-bearing realization relations and descent separation
-/

namespace AuditSurvival
namespace Realizer

structure RealizerRelationData where
  relationId : String
  kind : RelationKind
  subject : String
  actor : ActorId
  implementation : String
  specification : String
  evidenceRef : String
  deriving Repr, DecidableEq

def RealizerRelationData.Valid (data : RealizerRelationData) : Prop :=
  data.kind = .realization ∧
  data.relationId ≠ "" ∧ data.subject ≠ "" ∧ data.actor ≠ "" ∧
  data.implementation ≠ "" ∧ data.specification ≠ "" ∧
  data.evidenceRef ≠ ""

instance (data : RealizerRelationData) : Decidable data.Valid := by
  unfold RealizerRelationData.Valid
  infer_instance

structure RealizerRelationWitness where
  data : RealizerRelationData
  valid : data.Valid

/-- Finite semantic realization case used to separate realization from descent. -/
structure FiniteRealizationCase (Micro Public Output : Type) where
  implementation : Micro → Output
  specification : Micro → Output
  publicLens : Micro → Public
  realizes : ∀ x, implementation x = specification x

/-- The specification semantically descends through the declared public lens. -/
def SemanticDescends (case : FiniteRealizationCase Micro Public Output) : Prop :=
  ∃ factor : Public → Output,
    ∀ x, factor (case.publicLens x) = case.specification x

/-- Exact two-state realization whose public lens forgets the output bit. -/
def boolRealizationWithoutDescent : FiniteRealizationCase Bool Unit Bool :=
  { implementation := fun value => value
    specification := fun value => value
    publicLens := fun _ => ()
    realizes := by intro value; rfl }

theorem boolRealizationWithoutDescent_no_factor :
    ¬ SemanticDescends boolRealizationWithoutDescent := by
  intro hDescent
  rcases hDescent with ⟨factor, hFactor⟩
  have hTrue := hFactor true
  have hFalse := hFactor false
  have contradiction : true = false := by
    calc
      true = factor () := hTrue.symm
      _ = false := hFalse
  cases contradiction

/-- One microstate is too small to witness realization without descent. -/
theorem unit_micro_always_descends
    (case : FiniteRealizationCase Unit Unit Output) :
    SemanticDescends case := by
  refine ⟨fun _ => case.specification (), ?_⟩
  intro x
  cases x
  rfl

end Realizer
end AuditSurvival
