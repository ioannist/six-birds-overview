import AuditSurvival.Provenance.Laundering

/-!
# AST-T6 — append-only provenance-audit closure
-/

namespace AuditSurvival
namespace Provenance

private def synthesisAttribution : AttributionRef :=
  { executor := "executor", observer := "observer", observerCost := 1,
    hiddenExecutor := false }

private def synthesisEvidence : AuditEvidenceRecord :=
  { claimRef := "claim", evidenceRefs := ["evidence"],
    checkRules := ["rule"], checkResults := ["pass"],
    sourceRefs := ["source-A"], visibilityCheck := "pass",
    thresholdCheck := "not-applicable", circularityCheck := "pass",
    nonclaims := ["not causal"], provenance := ["receipt"] }

private def synthesisSourceA : SourceRef :=
  { sourceId := "source-A", version := "v1", root := "root-A",
    subject := "payload", kind := .external, disposition := .accepted }

private def synthesisSourceB : SourceRef :=
  { sourceId := "source-B", version := "v2", root := "root-B",
    subject := "payload", kind := .generated, disposition := .accepted }

private def synthesisEvent : ProvenanceEvent :=
  { eventId := "event-1", subject := "claim", implementation := "impl",
    sourceRoot := "root-A", sourceVersion := "v1",
    disposition := .compiled, stage := 1 }

private def synthesisGenealogyA : Genealogy :=
  { sources := [synthesisSourceA],
    price := { PriceProfile.zero with source := 1 },
    bridges := [], audits := [], attribution := synthesisAttribution,
    residuals := [], nonclaims := [], history := [synthesisEvent] }

private def synthesisGenealogyB : Genealogy :=
  { synthesisGenealogyA with
    sources := [synthesisSourceB],
    price := { PriceProfile.zero with audit := 1 } }

private def synthesisCurrent : CurrentProvenanceView :=
  { itemId := "item", packageId := "pkg", implementation := "impl",
    disposition := .compiled }

private def synthesisRecordA : ProvenanceRecord :=
  { current := synthesisCurrent, genealogy := synthesisGenealogyA,
    evidence := synthesisEvidence }

private def synthesisRecordB : ProvenanceRecord :=
  { current := synthesisCurrent, genealogy := synthesisGenealogyB,
    evidence := synthesisEvidence }

private theorem synthesis_same_current_view :
    synthesisRecordA.current = synthesisRecordB.current := rfl

private theorem synthesis_different_genealogy :
    synthesisRecordA.genealogy ≠ synthesisRecordB.genealogy := by decide

private def synthesisSourcePrice : PriceProfile :=
  { PriceProfile.zero with source := 1 }

private def synthesisAuditPrice : PriceProfile :=
  { PriceProfile.zero with audit := 1 }

private theorem synthesis_equal_scalar_prices :
    PriceProfile.total synthesisSourcePrice =
      PriceProfile.total synthesisAuditPrice := by decide

private theorem synthesis_different_price_vectors :
    synthesisSourcePrice ≠ synthesisAuditPrice := by decide

/-- Equal current views do not in general reflect equal genealogies. -/
theorem current_view_does_not_reflect_genealogy :
    ∃ first second : ProvenanceRecord,
      first.current = second.current ∧ first.genealogy ≠ second.genealogy := by
  exact ⟨synthesisRecordA, synthesisRecordB,
    synthesis_same_current_view, synthesis_different_genealogy⟩

/-- Provenance is a receipt-valued audit class, not a numerical audit class. -/
theorem provenance_audit_class_is_not_numerical :
    AuditClass.provenance ≠ AuditClass.numericalOrStructural := by decide

private def synthesisResidual : ResidualRef :=
  { residualId := "residual-1", subject := "residual obligation",
    disposition := .accepted }

private def synthesisDischargeEvent : ProvenanceEvent :=
  { eventId := "discharge-1", subject := "residual obligation",
    implementation := "sweep", sourceRoot := "root-A", sourceVersion := "v1",
    disposition := .discharged, stage := 2 }

private def synthesisSweep : ResidualSweep :=
  { sweepId := "sweep-1", residualId := "residual-1",
    action := "discharge", reason := "obligation resolved",
    event := synthesisDischargeEvent }

private def synthesisScopeChange : ResidualScopeChange :=
  { oldResiduals := [synthesisResidual], newResiduals := [],
    oldHistory := [synthesisEvent],
    newHistory := [synthesisEvent, synthesisDischargeEvent],
    sweeps := [synthesisSweep] }

private theorem synthesis_scope_change_valid :
    synthesisScopeChange.PreservesOrSweeps := by
  constructor
  · simpa [synthesisScopeChange] using
      (AppendOnly.append [synthesisEvent] synthesisDischargeEvent)
  · intro residual hOld
    have hResidual : residual = synthesisResidual := by
      simpa [synthesisScopeChange] using hOld
    subst residual
    right
    exact ⟨synthesisSweep,
      by simp [synthesisScopeChange],
      by simp [SweepCovers, synthesisSweep, synthesisResidual,
        synthesisDischargeEvent],
      by simp [synthesisScopeChange, synthesisSweep]⟩

private theorem synthesis_residual_deleted :
    ResidualDeleted synthesisScopeChange.oldResiduals
      synthesisScopeChange.newResiduals synthesisResidual := by
  simp [ResidualDeleted, synthesisScopeChange, synthesisResidual]

/-- Complete Phase-4 provenance closure conclusion. -/
structure ClosureConclusion where
  appendOnlyPreservesOccurrence :
    ∀ {Entry : Type} {old newer : List Entry},
      AppendOnly old newer → OccurrencePreserving old newer
  statusUpdatesAppend :
    ∀ history event disposition stage,
      AppendOnly history (appendStatusUpdate history event disposition stage)
  compilationPreserves :
    ∀ compilation record, Compilation.PersistenceConclusion compilation record
  presentationPreservesPrice :
    ∀ (change : Renaming) (genealogy : Genealogy),
      (change.transportGenealogy genealogy).price = genealogy.price
  presentationPreservesSourceVersion :
    ∀ (change : Renaming) (source : SourceRef),
      (change.transportSource source).version = source.version
  presentationPreservesCompleteGenealogy :
    ∀ (change : Renaming) (record : ProvenanceRecord),
      Renaming.PresentationTransportConclusion change record
  presentationPreservesOccurrences :
    ∀ (change : Renaming) (record : ProvenanceRecord)
      (event : ProvenanceEvent),
      event ∈ record.genealogy.history →
      change.transportEvent event ∈
        (change.transportRecord record).genealogy.history
  peerTransportWithoutJoin :
    ∀ transport, PeerTransportRecord.WithoutJoin transport →
      transport.provenancePreserved = true ∧
      transport.formsComposite = false ∧
      transport.transfersAuthorship = false ∧
      transport.transfersOwnership = false ∧
      transport.transfersEndogeny = false
  compatibleCompositionAccumulates :
    ∀ first second compatibility,
      RouteReceipt.CompositionConclusion first second compatibility
  lawfulTransformCompositionSources :
    ∀ first second record source,
      source ∈ record.genealogy.sources →
      (second.sourceMap (first.sourceMap source)) ∈
        ((LawfulTransform.«then» first second).run record).genealogy.sources
  lawfulTransformCompositionOccurrences :
    ∀ first second record event,
      event ∈ record.genealogy.history →
      (second.eventMap (first.eventMap event)) ∈
        ((LawfulTransform.«then» first second).run record).genealogy.history
  currentViewDoesNotReflectGenealogy :
    ∃ witness : CurrentViewNonreflectionWitness,
      witness.first.current = witness.second.current ∧
      witness.first.genealogy ≠ witness.second.genealogy
  scalarTotalDoesNotDeterminePrice :
    ∃ first second : PriceProfile,
      PriceProfile.total first = PriceProfile.total second ∧ first ≠ second
  noNatScalarRepresentsTypedPriceOrder :
    ∀ score : PriceProfile → Nat,
      ¬ PriceProfile.NatScoreRepresentsDominance score
  removedResidualHasDispositionEvent :
    ∀ (change : ResidualScopeChange) (residual : ResidualRef),
      change.PreservesOrSweeps →
      ResidualDeleted change.oldResiduals change.newResiduals residual →
      ∃ sweep, sweep ∈ change.sweeps ∧ SweepCovers sweep residual ∧
        sweep.event ∈ change.newHistory
  silentResidualDeletionInvalid :
    ∀ change, ResidualScopeChange.SilentDeletion change →
      ¬ ResidualScopeChange.PreservesOrSweeps change

/-- AST-T6. Provenance audits form an append-only, source-preserving,
composition-closed calculus. Projection to a current view is not reflecting,
and silent residual deletion is invalid rather than an audit improvement. -/
def AST_T6_append_only_provenance_audit_closure : ClosureConclusion := by
  refine {
    appendOnlyPreservesOccurrence := ?_,
    statusUpdatesAppend := ?_,
    compilationPreserves := ?_,
    presentationPreservesPrice := ?_,
    presentationPreservesSourceVersion := ?_,
    presentationPreservesCompleteGenealogy := ?_,
    presentationPreservesOccurrences := ?_,
    peerTransportWithoutJoin := ?_,
    compatibleCompositionAccumulates := ?_,
    lawfulTransformCompositionSources := ?_,
    lawfulTransformCompositionOccurrences := ?_,
    currentViewDoesNotReflectGenealogy := ?_,
    scalarTotalDoesNotDeterminePrice := ?_,
    noNatScalarRepresentsTypedPriceOrder := ?_,
    removedResidualHasDispositionEvent := ?_,
    silentResidualDeletionInvalid := ?_ }
  · intro Entry old newer hExtends
    exact AppendOnly.occurrencePreserving hExtends
  · intro history event disposition stage
    exact statusUpdate_extends history event disposition stage
  · intro compilation record
    exact Compilation.compilation_preserves_historical_provenance compilation record
  · intro change genealogy
    exact Renaming.transportGenealogy_price change genealogy
  · intro change source
    exact Renaming.transportSource_version change source
  · intro change record
    exact Renaming.transport_preserves_complete_genealogy change record
  · intro change record event hEvent
    exact Renaming.transport_occurrence change hEvent
  · intro transport hTransport
    exact ⟨PeerTransportRecord.withoutJoin_preserves_provenance hTransport,
      hTransport.noComposite, hTransport.noAuthorshipTransfer,
      hTransport.noOwnershipTransfer, hTransport.noEndogenyTransfer⟩
  · intro first second compatibility
    exact RouteReceipt.compose_accumulates_ledgers first second compatibility
  · intro first second record source hSource
    exact LawfulTransform.then_sourcePreserving first second record source hSource
  · intro first second record event hEvent
    exact LawfulTransform.then_occurrencePreserving first second record event hEvent
  · let witness : CurrentViewNonreflectionWitness :=
      { first := synthesisRecordA, second := synthesisRecordB,
        sameCurrentView := synthesis_same_current_view,
        differentGenealogy := synthesis_different_genealogy }
    exact ⟨witness, witness.sameCurrentView, witness.differentGenealogy⟩
  · exact ⟨synthesisSourcePrice, synthesisAuditPrice,
      synthesis_equal_scalar_prices, synthesis_different_price_vectors⟩
  · intro score
    exact PriceProfile.no_nat_score_represents_dominance score
  · intro change residual hValid hDeleted
    exact removed_residual_has_explicit_disposition_event
      change hValid residual hDeleted
  · intro change hSilent
    exact silent_deletion_invalid change hSilent

/-- Equal scalar totals do not determine the typed nine-coordinate price. -/
theorem provenance_scalar_total_does_not_determine_price :
    ∃ first second : PriceProfile,
      PriceProfile.total first = PriceProfile.total second ∧ first ≠ second :=
  AST_T6_append_only_provenance_audit_closure.scalarTotalDoesNotDeterminePrice

/-- There is no faithful natural-number order representation of the native
componentwise typed price order.  Arbitrary encodings are not ruled out. -/
theorem provenance_has_no_scalar_fallback (score : PriceProfile → Nat) :
    ¬ PriceProfile.NatScoreRepresentsDominance score :=
  AST_T6_append_only_provenance_audit_closure
    |>.noNatScalarRepresentsTypedPriceOrder score

end Provenance

/-- Short public umbrella name. -/
def AST_T6 : Provenance.ClosureConclusion :=
  Provenance.AST_T6_append_only_provenance_audit_closure

end AuditSurvival
