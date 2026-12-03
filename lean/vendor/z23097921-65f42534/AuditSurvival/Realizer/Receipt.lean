import AuditSurvival.Provenance
import AuditSurvival.Realizer.Completeness

/-!
# Realizer receipts

A complete receipt is stored as a public current view together with a richer
enrichment payload.  The enrichment reuses Paper 2 / Phase 4 genealogy,
price, audit, residual, nonclaim, and history objects.
-/

namespace AuditSurvival
namespace Realizer

structure BehaviorView where
  subject : String
  behaviorId : String
  inputSignature : String
  outputSignature : String
  deriving Repr, DecidableEq

structure CurrentRealizationView where
  behavior : BehaviorView
  packageId : PackageId
  scopeId : ScopeId
  currentRealizer : ActorId
  currentImplementation : String
  disposition : Provenance.Disposition
  deriving Repr, DecidableEq

inductive SupportDeclaration where
  | internallyCarried
  | namedExternal
  | hiddenOrUnpriced
  | undeclared
  deriving Repr, DecidableEq

inductive SourceStanding where
  | nativeAccepted
  | externalAccepted
  | fallback
  | unknown
  | contradictory
  deriving Repr, DecidableEq

structure InstrumentRecord where
  instrumentId : String
  owner : ActorId
  interfaceId : String
  hidden : Bool
  deriving Repr, DecidableEq

structure VisibilityRecord where
  visibilityId : String
  publicReadout : String
  bridgeRef : String
  visible : Bool
  deriving Repr, DecidableEq

inductive PaymentMode where
  | paid
  | certifiedZero
  | notApplicable
  deriving Repr, DecidableEq

structure BudgetPaymentRecord where
  allocation : Provenance.PriceProfile
  spend : Provenance.PriceProfile
  mode : PaymentMode
  paymentRef : String
  deriving Repr, DecidableEq

structure ValidityWindow where
  startStage : Nat
  endStage : Option Nat
  condition : String
  deriving Repr, DecidableEq

/-- Exactly the fields omitted by the public current view. -/
structure RealizerEnrichmentData where
  relation : RealizerRelationWitness
  roleEntries : List RealizerEntry
  occurrence : Option RealizerOccurrenceWitness
  realizationMap : String
  hostOrCarrier : String
  instrument : InstrumentRecord
  visibility : VisibilityRecord
  sourceOfTruthPolicy : String
  sourceStanding : SourceStanding
  supportDeclaration : SupportDeclaration
  budgetPayment : BudgetPaymentRecord
  genealogy : Provenance.Genealogy
  auditRecord : Provenance.AuditEvidenceRecord
  validityWindow : ValidityWindow
  transportHistory : List String
  completeness : RealizerCompletenessStatus

structure RealizerReceipt where
  current : CurrentRealizationView
  enrichment : RealizerEnrichmentData

namespace RealizerReceipt

def WellFormed (receipt : RealizerReceipt) : Prop :=
  receipt.current.behavior.subject = receipt.enrichment.relation.data.subject ∧
  receipt.current.currentRealizer = receipt.enrichment.relation.data.actor ∧
  receipt.current.currentImplementation =
    receipt.enrichment.relation.data.implementation ∧
  (∀ entry ∈ receipt.enrichment.roleEntries,
    RealizerEntry.WellFormed entry) ∧
  receipt.enrichment.completeness.HasNamedWitness

instance (receipt : RealizerReceipt) : Decidable receipt.WellFormed := by
  unfold WellFormed
  infer_instance

end RealizerReceipt

/-- Proof-bearing admission of one structurally coherent receipt.  Phase 6
adds credit, authorization, carriedness, and semantic completeness gates. -/
structure VerifiedRealizerReceipt where
  receipt : RealizerReceipt
  wellFormed : receipt.WellFormed

/-- A realizer-valued audit, kept separate from numerical and provenance-only
audits while reusing the provenance payload. -/
structure RealizerAuditSpec (Package : Type) where
  auditId : AuditId
  evaluate : Package → RealizerReceipt

namespace RealizerAuditSpec

def toAuditSpec (audit : RealizerAuditSpec Package) : AuditSpec Package :=
  AuditSpec.constant audit.auditId .realizer .realizerRecord audit.evaluate

end RealizerAuditSpec

end Realizer
end AuditSurvival
