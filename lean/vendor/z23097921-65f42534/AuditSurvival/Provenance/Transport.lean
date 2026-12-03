import AuditSurvival.Provenance.Composition

/-!
# Source-preserving presentation and peer transport
-/

namespace AuditSurvival
namespace Provenance

structure IdBijection where
  toFun : String → String
  invFun : String → String
  leftInv : ∀ value, invFun (toFun value) = value
  rightInv : ∀ value, toFun (invFun value) = value

namespace IdBijection

def identity : IdBijection where
  toFun := id
  invFun := id
  leftInv := by intro; rfl
  rightInv := by intro; rfl

def comp (second first : IdBijection) : IdBijection where
  toFun := second.toFun ∘ first.toFun
  invFun := first.invFun ∘ second.invFun
  leftInv := by
    intro value
    simp [first.leftInv, second.leftInv]
  rightInv := by
    intro value
    simp [first.rightInv, second.rightInv]

end IdBijection

/-- Lawful presentation change may rename identifiers but not semantic source
roots, versions, prices, or list order. -/
structure Renaming where
  package : IdBijection
  source : IdBijection
  bridge : IdBijection
  audit : IdBijection
  residual : IdBijection
  nonclaim : IdBijection
  event : IdBijection
  implementation : IdBijection

namespace Renaming

def identity : Renaming where
  package := IdBijection.identity
  source := IdBijection.identity
  bridge := IdBijection.identity
  audit := IdBijection.identity
  residual := IdBijection.identity
  nonclaim := IdBijection.identity
  event := IdBijection.identity
  implementation := IdBijection.identity

def transportSource (change : Renaming) (source : SourceRef) : SourceRef :=
  { source with sourceId := change.source.toFun source.sourceId }

def transportBridge (change : Renaming) (bridge : BridgeRef) : BridgeRef :=
  { bridge with
    bridgeId := change.bridge.toFun bridge.bridgeId,
    sourcePackage := change.package.toFun bridge.sourcePackage,
    targetPackage := change.package.toFun bridge.targetPackage }

def transportAudit (change : Renaming) (audit : AuditRef) : AuditRef :=
  { audit with auditId := change.audit.toFun audit.auditId }

def transportResidual (change : Renaming) (residual : ResidualRef) : ResidualRef :=
  { residual with residualId := change.residual.toFun residual.residualId }

def transportNonclaim (change : Renaming) (nonclaim : NonclaimRef) : NonclaimRef :=
  { nonclaim with nonclaimId := change.nonclaim.toFun nonclaim.nonclaimId }

def transportEvent (change : Renaming) (event : ProvenanceEvent) : ProvenanceEvent :=
  { event with
    eventId := change.event.toFun event.eventId,
    implementation := change.implementation.toFun event.implementation }

/-- Evidence source identifiers are renamed coherently; semantic evidence
contents and ordering are retained. -/
def transportEvidence (change : Renaming)
    (evidence : AuditEvidenceRecord) : AuditEvidenceRecord :=
  { evidence with
    sourceRefs := evidence.sourceRefs.map change.source.toFun }

def transportGenealogy (change : Renaming) (genealogy : Genealogy) : Genealogy :=
  { genealogy with
    sources := genealogy.sources.map change.transportSource,
    bridges := genealogy.bridges.map change.transportBridge,
    audits := genealogy.audits.map change.transportAudit,
    residuals := genealogy.residuals.map change.transportResidual,
    nonclaims := genealogy.nonclaims.map change.transportNonclaim,
    history := genealogy.history.map change.transportEvent }

def transportCurrent (change : Renaming)
    (current : CurrentProvenanceView) : CurrentProvenanceView :=
  { current with
    packageId := change.package.toFun current.packageId,
    implementation := change.implementation.toFun current.implementation }

def transportRecord (change : Renaming) (record : ProvenanceRecord) :
    ProvenanceRecord :=
  { current := change.transportCurrent record.current,
    genealogy := change.transportGenealogy record.genealogy,
    evidence := change.transportEvidence record.evidence }

@[simp] theorem transportSource_version (change : Renaming) (source : SourceRef) :
    (change.transportSource source).version = source.version := rfl

@[simp] theorem transportSource_root (change : Renaming) (source : SourceRef) :
    (change.transportSource source).root = source.root := rfl

@[simp] theorem transportSource_subject (change : Renaming) (source : SourceRef) :
    (change.transportSource source).subject = source.subject := rfl

@[simp] theorem transportEvent_sourceRoot (change : Renaming)
    (event : ProvenanceEvent) :
    (change.transportEvent event).sourceRoot = event.sourceRoot := rfl

@[simp] theorem transportEvent_sourceVersion (change : Renaming)
    (event : ProvenanceEvent) :
    (change.transportEvent event).sourceVersion = event.sourceVersion := rfl

@[simp] theorem transportEvidence_source_count (change : Renaming)
    (evidence : AuditEvidenceRecord) :
    (change.transportEvidence evidence).sourceRefs.length =
      evidence.sourceRefs.length := by
  simp [transportEvidence]

@[simp] theorem transportGenealogy_price (change : Renaming)
    (genealogy : Genealogy) :
    (change.transportGenealogy genealogy).price = genealogy.price := rfl

@[simp] theorem transportGenealogy_attribution (change : Renaming)
    (genealogy : Genealogy) :
    (change.transportGenealogy genealogy).attribution = genealogy.attribution := rfl

@[simp] theorem transportRecord_history_length (change : Renaming)
    (record : ProvenanceRecord) :
    (change.transportRecord record).genealogy.history.length =
      record.genealogy.history.length := by
  simp [transportRecord, transportGenealogy]

/-- Complete presentation-transport receipt: identifiers are renamed through
bijections while every semantic genealogy coordinate and chronological order
is retained. -/
structure PresentationTransportConclusion (change : Renaming)
    (record : ProvenanceRecord) : Prop where
  currentTransported :
    (change.transportRecord record).current =
      change.transportCurrent record.current
  sourcesTransported :
    (change.transportRecord record).genealogy.sources =
      record.genealogy.sources.map change.transportSource
  pricePreserved :
    (change.transportRecord record).genealogy.price = record.genealogy.price
  bridgesTransported :
    (change.transportRecord record).genealogy.bridges =
      record.genealogy.bridges.map change.transportBridge
  auditsTransported :
    (change.transportRecord record).genealogy.audits =
      record.genealogy.audits.map change.transportAudit
  attributionPreserved :
    (change.transportRecord record).genealogy.attribution =
      record.genealogy.attribution
  residualsTransported :
    (change.transportRecord record).genealogy.residuals =
      record.genealogy.residuals.map change.transportResidual
  nonclaimsTransported :
    (change.transportRecord record).genealogy.nonclaims =
      record.genealogy.nonclaims.map change.transportNonclaim
  historyTransported :
    (change.transportRecord record).genealogy.history =
      record.genealogy.history.map change.transportEvent

/-- A lawful presentation change transports the complete genealogy rather than
only the current view. -/
theorem transport_preserves_complete_genealogy
    (change : Renaming) (record : ProvenanceRecord) :
    PresentationTransportConclusion change record := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem transport_occurrence (change : Renaming) {record : ProvenanceRecord}
    {event : ProvenanceEvent} (hEvent : event ∈ record.genealogy.history) :
    change.transportEvent event ∈
      (change.transportRecord record).genealogy.history := by
  simpa [transportRecord, transportGenealogy] using
    List.mem_map_of_mem (f := change.transportEvent) hEvent

end Renaming

/-- Exact Phase-4 source-preservation predicate.  Identifier renaming is
allowed, but the declared source version and semantic root must survive. -/
def SourcePreserving (sourceMap : SourceRef → SourceRef)
    (old newer : Genealogy) : Prop :=
  ∀ source, source ∈ old.sources →
    sourceMap source ∈ newer.sources ∧
    (sourceMap source).version = source.version ∧
    (sourceMap source).root = source.root

/-- A generic lawful provenance transformation preserves source roots/versions
and historical occurrences through explicit maps. -/
structure LawfulTransform where
  run : ProvenanceRecord → ProvenanceRecord
  sourceMap : SourceRef → SourceRef
  eventMap : ProvenanceEvent → ProvenanceEvent
  sourcePreserving : ∀ record,
    SourcePreserving sourceMap record.genealogy (run record).genealogy
  occurrencePreserving : ∀ record event,
    event ∈ record.genealogy.history →
    eventMap event ∈ (run record).genealogy.history

namespace LawfulTransform

def identity : LawfulTransform where
  run := id
  sourceMap := id
  eventMap := id
  sourcePreserving := by intro record source h; exact ⟨h, rfl, rfl⟩
  occurrencePreserving := by intro record event h; exact h

def «then» (first second : LawfulTransform) : LawfulTransform where
  run := second.run ∘ first.run
  sourceMap := second.sourceMap ∘ first.sourceMap
  eventMap := second.eventMap ∘ first.eventMap
  sourcePreserving := by
    intro record source hSource
    rcases first.sourcePreserving record source hSource with
      ⟨hFirst, hFirstVersion, hFirstRoot⟩
    rcases second.sourcePreserving (first.run record) (first.sourceMap source) hFirst with
      ⟨hSecond, hSecondVersion, hSecondRoot⟩
    exact ⟨hSecond,
      hSecondVersion.trans hFirstVersion,
      hSecondRoot.trans hFirstRoot⟩
  occurrencePreserving := by
    intro record event hEvent
    exact second.occurrencePreserving (first.run record) (first.eventMap event)
      (first.occurrencePreserving record event hEvent)

theorem then_sourcePreserving (first second : LawfulTransform)
    (record : ProvenanceRecord) (source : SourceRef)
    (hSource : source ∈ record.genealogy.sources) :
    (second.sourceMap (first.sourceMap source)) ∈
      ((«then» first second).run record).genealogy.sources :=
  ((«then» first second).sourcePreserving record source hSource).1

theorem then_occurrencePreserving (first second : LawfulTransform)
    (record : ProvenanceRecord) (event : ProvenanceEvent)
    (hEvent : event ∈ record.genealogy.history) :
    (second.eventMap (first.eventMap event)) ∈
      ((«then» first second).run record).genealogy.history :=
  («then» first second).occurrencePreserving record event hEvent

end LawfulTransform

/-- Peer transport keeps destination ownership and payload source while not
silently granting authorship, ownership transfer, endogeny, or join status. -/
structure PeerTransportRecord where
  sourcePackage : PackageId
  destinationPackage : PackageId
  payloadSource : SourceId
  destinationOwnsItself : Bool
  payloadCertified : Bool
  provenancePreserved : Bool
  formsComposite : Bool
  transfersAuthorship : Bool
  transfersOwnership : Bool
  transfersEndogeny : Bool
  deriving Repr, DecidableEq

namespace PeerTransportRecord

def WellFormed (transport : PeerTransportRecord) : Prop :=
  transport.sourcePackage ≠ "" ∧ transport.destinationPackage ≠ "" ∧
  transport.payloadSource ≠ "" ∧
  transport.destinationOwnsItself = true ∧
  transport.payloadCertified = true ∧
  transport.provenancePreserved = true

instance (transport : PeerTransportRecord) : Decidable transport.WellFormed := by
  unfold WellFormed
  infer_instance

structure WithoutJoin (transport : PeerTransportRecord) : Prop where
  wellFormed : WellFormed transport
  noComposite : transport.formsComposite = false
  noAuthorshipTransfer : transport.transfersAuthorship = false
  noOwnershipTransfer : transport.transfersOwnership = false
  noEndogenyTransfer : transport.transfersEndogeny = false

theorem withoutJoin_preserves_provenance {transport : PeerTransportRecord}
    (h : WithoutJoin transport) : transport.provenancePreserved = true :=
  h.wellFormed.2.2.2.2.2

theorem withoutJoin_preserves_destination_ownership
    {transport : PeerTransportRecord} (h : WithoutJoin transport) :
    transport.destinationOwnsItself = true := h.wellFormed.2.2.2.1

end PeerTransportRecord

/-- Same current view does not reflect full genealogy. -/
structure CurrentViewNonreflectionWitness where
  first : ProvenanceRecord
  second : ProvenanceRecord
  sameCurrentView : first.current = second.current
  differentGenealogy : first.genealogy ≠ second.genealogy

end Provenance
end AuditSurvival
