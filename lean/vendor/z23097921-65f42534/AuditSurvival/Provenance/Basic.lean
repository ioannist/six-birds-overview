import AuditSurvival.Survival.Phase4

/-!
# Receipt-valued provenance audits

Provenance values are structured histories and ledgers.  They are deliberately
not coerced to numerical audit scores.
-/

namespace AuditSurvival
namespace Provenance

inductive Disposition where
  | proposed
  | accepted
  | failed
  | revoked
  | refunded
  | withdrawn
  | superseded
  | discharged
  | compiled
  deriving Repr, DecidableEq

inductive SourceKind where
  | native
  | external
  | inherited
  | recognized
  | generated
  deriving Repr, DecidableEq

structure SourceRef where
  sourceId : String
  version : String
  root : String
  subject : String
  kind : SourceKind
  disposition : Disposition
  deriving Repr, DecidableEq

structure BridgeRef where
  bridgeId : String
  sourcePackage : PackageId
  targetPackage : PackageId
  addedHypotheses : List String
  lostHypotheses : List String
  disposition : Disposition
  deriving Repr, DecidableEq

structure AuditRef where
  auditId : String
  subject : String
  location : String
  disposition : Disposition
  deriving Repr, DecidableEq

structure ResidualRef where
  residualId : String
  subject : String
  disposition : Disposition
  deriving Repr, DecidableEq

structure NonclaimRef where
  nonclaimId : String
  statement : String
  deriving Repr, DecidableEq

structure AttributionRef where
  executor : String
  observer : String
  observerCost : Nat
  hiddenExecutor : Bool
  deriving Repr, DecidableEq

/-- Paper-2-compatible nine-coordinate price vector. -/
structure PriceProfile where
  assumption : Nat
  source : Nat
  interface : Nat
  apparatus : Nat
  computation : Nat
  audit : Nat
  maintenance : Nat
  observer : Nat
  residual : Nat
  deriving Repr, DecidableEq

namespace PriceProfile

def total (price : PriceProfile) : Nat :=
  price.assumption + price.source + price.interface + price.apparatus +
    price.computation + price.audit + price.maintenance + price.observer +
    price.residual

def zero : PriceProfile := {
  assumption := 0, source := 0, interface := 0, apparatus := 0,
  computation := 0, audit := 0, maintenance := 0, observer := 0,
  residual := 0 }

def add (left right : PriceProfile) : PriceProfile := {
  assumption := left.assumption + right.assumption
  source := left.source + right.source
  interface := left.interface + right.interface
  apparatus := left.apparatus + right.apparatus
  computation := left.computation + right.computation
  audit := left.audit + right.audit
  maintenance := left.maintenance + right.maintenance
  observer := left.observer + right.observer
  residual := left.residual + right.residual }

/-- `left` is no more expensive than `right` in every typed coordinate. -/
def Dominates (left right : PriceProfile) : Prop :=
  left.assumption ≤ right.assumption ∧
  left.source ≤ right.source ∧
  left.interface ≤ right.interface ∧
  left.apparatus ≤ right.apparatus ∧
  left.computation ≤ right.computation ∧
  left.audit ≤ right.audit ∧
  left.maintenance ≤ right.maintenance ∧
  left.observer ≤ right.observer ∧
  left.residual ≤ right.residual

def Incomparable (left right : PriceProfile) : Prop :=
  ¬ Dominates left right ∧ ¬ Dominates right left

instance (left right : PriceProfile) : Decidable (Dominates left right) := by
  unfold Dominates
  infer_instance

instance (left right : PriceProfile) : Decidable (Incomparable left right) := by
  unfold Incomparable
  infer_instance

def sourceUnit : PriceProfile := { zero with source := 1 }
def auditUnit : PriceProfile := { zero with audit := 1 }

theorem source_audit_incomparable : Incomparable sourceUnit auditUnit := by
  decide

/-- A natural-number score faithfully represents the native price order only
when it both preserves and reflects componentwise dominance. -/
def NatScoreRepresentsDominance (score : PriceProfile → Nat) : Prop :=
  ∀ left right, score left ≤ score right ↔ Dominates left right

/-- No natural-number score preserves and reflects the full typed price order.
This does not deny arbitrary encodings; it denies a faithful scalar order. -/
theorem no_nat_score_represents_dominance (score : PriceProfile → Nat) :
    ¬ NatScoreRepresentsDominance score := by
  intro hScore
  rcases Nat.le_total (score sourceUnit) (score auditUnit) with hle | hge
  · exact source_audit_incomparable.1 ((hScore sourceUnit auditUnit).mp hle)
  · exact source_audit_incomparable.2 ((hScore auditUnit sourceUnit).mp hge)

@[simp] theorem zero_add (price : PriceProfile) : add zero price = price := by
  cases price
  simp [add, zero]

@[simp] theorem add_zero (price : PriceProfile) : add price zero = price := by
  cases price
  simp [add, zero]

@[simp] theorem add_assoc (a b c : PriceProfile) :
    add (add a b) c = add a (add b c) := by
  cases a
  cases b
  cases c
  simp [add, Nat.add_assoc]

end PriceProfile

structure ProvenanceEvent where
  eventId : String
  subject : String
  implementation : String
  sourceRoot : String
  sourceVersion : String
  disposition : Disposition
  stage : Nat
  deriving Repr, DecidableEq

/-- Finite evidence record, distinct from every numerical audit functional. -/
structure AuditEvidenceRecord where
  claimRef : String
  evidenceRefs : List String
  checkRules : List String
  checkResults : List String
  sourceRefs : List SourceId
  visibilityCheck : String
  thresholdCheck : String
  circularityCheck : String
  nonclaims : List String
  provenance : List String
  deriving Repr, DecidableEq

structure Genealogy where
  sources : List SourceRef
  price : PriceProfile
  bridges : List BridgeRef
  audits : List AuditRef
  attribution : AttributionRef
  residuals : List ResidualRef
  nonclaims : List NonclaimRef
  history : List ProvenanceEvent
  deriving Repr, DecidableEq

structure CurrentProvenanceView where
  itemId : String
  packageId : PackageId
  implementation : String
  disposition : Disposition
  deriving Repr, DecidableEq

structure ProvenanceRecord where
  current : CurrentProvenanceView
  genealogy : Genealogy
  evidence : AuditEvidenceRecord
  deriving Repr, DecidableEq

/-- Ordered additions made by one receipted transformation. -/
structure ProvenanceDelta where
  sources : List SourceRef
  price : PriceProfile
  bridges : List BridgeRef
  audits : List AuditRef
  residuals : List ResidualRef
  nonclaims : List NonclaimRef
  history : List ProvenanceEvent
  deriving Repr, DecidableEq

namespace ProvenanceDelta

def zero : ProvenanceDelta := {
  sources := []
  price := PriceProfile.zero
  bridges := []
  audits := []
  residuals := []
  nonclaims := []
  history := [] }

/-- Chronological combination: first `left`, then `right`. -/
def combine (left right : ProvenanceDelta) : ProvenanceDelta := {
  sources := left.sources ++ right.sources
  price := PriceProfile.add left.price right.price
  bridges := left.bridges ++ right.bridges
  audits := left.audits ++ right.audits
  residuals := left.residuals ++ right.residuals
  nonclaims := left.nonclaims ++ right.nonclaims
  history := left.history ++ right.history }

@[simp] theorem combine_zero_left (delta : ProvenanceDelta) :
    combine zero delta = delta := by
  cases delta
  simp [combine, zero]

@[simp] theorem combine_zero_right (delta : ProvenanceDelta) :
    combine delta zero = delta := by
  cases delta
  simp [combine, zero]

@[simp] theorem combine_assoc (a b c : ProvenanceDelta) :
    combine (combine a b) c = combine a (combine b c) := by
  cases a
  cases b
  cases c
  simp [combine, PriceProfile.add_assoc, List.append_assoc]

end ProvenanceDelta

/-- A receipt-valued audit rather than a scalar audit functional. -/
structure ProvenanceAuditSpec (Package : Type) where
  auditId : AuditId
  evaluate : Package → Genealogy

namespace ProvenanceAuditSpec

def toAuditSpec (audit : ProvenanceAuditSpec Package) : AuditSpec Package :=
  AuditSpec.constant audit.auditId .provenance .receiptHistory audit.evaluate

end ProvenanceAuditSpec

inductive ProvenanceSurvivalKind where
  | sourcePreserving
  | occurrencePreserving
  | appendOnly
  | accumulating
  | sweepRequired
  | invalidDeletion
  deriving Repr, DecidableEq

end Provenance
end AuditSurvival
