import AuditSurvival.Provenance.Transport

/-!
# Provenance-preserving compilation
-/

namespace AuditSurvival
namespace Provenance

/-- Compilation replaces the current implementation and appends a compiled
status event while retaining protected purchase genealogy. -/
structure Compilation where
  compiledImplementation : String
  compiledEvent : ProvenanceEvent
  nonemptyImplementation : compiledImplementation ≠ ""
  eventIsCompiled : compiledEvent.disposition = .compiled

namespace Compilation

def apply (compilation : Compilation) (record : ProvenanceRecord) :
    ProvenanceRecord :=
  { current := { record.current with
      implementation := compilation.compiledImplementation,
      disposition := .compiled },
    genealogy := { record.genealogy with
      history := appendEvent record.genealogy.history compilation.compiledEvent },
    evidence := record.evidence }

@[simp] theorem apply_sources (compilation : Compilation)
    (record : ProvenanceRecord) :
    (compilation.apply record).genealogy.sources = record.genealogy.sources := rfl

@[simp] theorem apply_price (compilation : Compilation)
    (record : ProvenanceRecord) :
    (compilation.apply record).genealogy.price = record.genealogy.price := rfl

@[simp] theorem apply_bridges (compilation : Compilation)
    (record : ProvenanceRecord) :
    (compilation.apply record).genealogy.bridges = record.genealogy.bridges := rfl

@[simp] theorem apply_audits (compilation : Compilation)
    (record : ProvenanceRecord) :
    (compilation.apply record).genealogy.audits = record.genealogy.audits := rfl

@[simp] theorem apply_residuals (compilation : Compilation)
    (record : ProvenanceRecord) :
    (compilation.apply record).genealogy.residuals = record.genealogy.residuals := rfl

@[simp] theorem apply_nonclaims (compilation : Compilation)
    (record : ProvenanceRecord) :
    (compilation.apply record).genealogy.nonclaims = record.genealogy.nonclaims := rfl

@[simp] theorem apply_history (compilation : Compilation)
    (record : ProvenanceRecord) :
    (compilation.apply record).genealogy.history =
      appendEvent record.genealogy.history compilation.compiledEvent := rfl

@[simp] theorem apply_implementation (compilation : Compilation)
    (record : ProvenanceRecord) :
    (compilation.apply record).current.implementation =
      compilation.compiledImplementation := rfl

@[simp] theorem apply_disposition (compilation : Compilation)
    (record : ProvenanceRecord) :
    (compilation.apply record).current.disposition = .compiled := rfl

theorem apply_extends_history (compilation : Compilation)
    (record : ProvenanceRecord) :
    AppendOnly record.genealogy.history
      (compilation.apply record).genealogy.history :=
  appendEvent_extends record.genealogy.history compilation.compiledEvent

theorem apply_preserves_old_event (compilation : Compilation)
    (record : ProvenanceRecord) {event : ProvenanceEvent}
    (hEvent : event ∈ record.genealogy.history) :
    event ∈ (compilation.apply record).genealogy.history :=
  AppendOnly.occurrencePreserving (compilation.apply_extends_history record)
    event hEvent

theorem apply_contains_compiled_event (compilation : Compilation)
    (record : ProvenanceRecord) :
    compilation.compiledEvent ∈ (compilation.apply record).genealogy.history :=
  appendEvent_contains_new record.genealogy.history compilation.compiledEvent

structure PersistenceConclusion (compilation : Compilation)
    (record : ProvenanceRecord) : Prop where
  currentChanged :
    (compilation.apply record).current.implementation =
      compilation.compiledImplementation
  sourcePreserved :
    (compilation.apply record).genealogy.sources = record.genealogy.sources
  pricePreserved :
    (compilation.apply record).genealogy.price = record.genealogy.price
  bridgePreserved :
    (compilation.apply record).genealogy.bridges = record.genealogy.bridges
  auditPreserved :
    (compilation.apply record).genealogy.audits = record.genealogy.audits
  residualPreserved :
    (compilation.apply record).genealogy.residuals = record.genealogy.residuals
  nonclaimPreserved :
    (compilation.apply record).genealogy.nonclaims = record.genealogy.nonclaims
  historyExtends :
    AppendOnly record.genealogy.history
      (compilation.apply record).genealogy.history

/-- Compilation changes current implementation without erasing provenance. -/
theorem compilation_preserves_historical_provenance
    (compilation : Compilation) (record : ProvenanceRecord) :
    PersistenceConclusion compilation record :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    compilation.apply_extends_history record⟩

end Compilation

end Provenance
end AuditSurvival
