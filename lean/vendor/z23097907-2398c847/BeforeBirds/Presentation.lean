import BeforeBirds.HistoricalReceipt

/-!
# Structural presentation equivalence and receipt transport

Presentation equivalence is generated from primitive structure: item
bijections, seed and closure transport, and bijective renaming of receipt
namespaces.  Neither freeness nor purchase preservation is stored as a field;
both are theorem conclusions.
-/
namespace BeforeBirds

/-- Structural equivalence of one fixed package.  The definition deliberately
contains neither `Free` preservation nor any purchase predicate. -/
structure PackagePresentationEquiv
    (source : TheoryPackage α) (target : TheoryPackage β) where
  itemEquiv : Bijection α β
  seed_transport : ∀ x, target.seed (itemEquiv.toFun x) ↔ source.seed x
  closure_transport : ∀ (s : α → Prop) (x : α),
    target.closure (itemEquiv.transport s) (itemEquiv.toFun x) ↔
      source.closure s x

namespace PackagePresentationEquiv

universe u v
variable {α : Type u} {β : Type v} {source : TheoryPackage α} {target : TheoryPackage β}

/-- Seed transport expressed at an arbitrary target presentation point. -/
theorem seed_transport_inv
    (equiv : PackagePresentationEquiv source target) (y : β) :
    target.seed y ↔ source.seed (equiv.itemEquiv.invFun y) := by
  have h := equiv.seed_transport (equiv.itemEquiv.invFun y)
  rw [equiv.itemEquiv.right_inv y] at h
  exact h

/-- Package-relative freeness is derived from seed and closure transport. -/
theorem free_iff
    (equiv : PackagePresentationEquiv source target) (x : α) :
    Free target (equiv.itemEquiv.toFun x) ↔ Free source x := by
  constructor
  · intro hTarget
    have hTransported :
        target.closure (equiv.itemEquiv.transport source.seed)
          (equiv.itemEquiv.toFun x) := by
      apply target.closure.monotone
        (s := target.seed)
        (t := equiv.itemEquiv.transport source.seed)
      · intro y hy
        exact (equiv.seed_transport_inv y).mp hy
      · exact hTarget
    exact (equiv.closure_transport source.seed x).mp hTransported
  · intro hSource
    have hTransported :
        target.closure (equiv.itemEquiv.transport source.seed)
          (equiv.itemEquiv.toFun x) :=
      (equiv.closure_transport source.seed x).mpr hSource
    apply target.closure.monotone
      (s := equiv.itemEquiv.transport source.seed)
      (t := target.seed)
    · intro y hy
      exact (equiv.seed_transport_inv y).mpr hy
    · exact hTransported

/-- Public presentation-invariance form for current free content. -/
theorem current_content_invariant
    (equiv : PackagePresentationEquiv source target) :
    ∀ x, Free source x ↔ Free target (equiv.itemEquiv.toFun x) := by
  intro x
  exact (equiv.free_iff x).symm

end PackagePresentationEquiv

/-- Independent bijections for the four Paper-1 local receipt coordinates. -/
structure LocalReceiptRenaming
    (Lost₁ Added₁ Freed₁ Residual₁
     Lost₂ Added₂ Freed₂ Residual₂ : Type) where
  lost : Bijection Lost₁ Lost₂
  added : Bijection Added₁ Added₂
  freed : Bijection Freed₁ Freed₂
  residual : Bijection Residual₁ Residual₂

namespace LocalReceiptRenaming

def identity
    (Lost Added Freed Residual : Type) :
    LocalReceiptRenaming Lost Added Freed Residual Lost Added Freed Residual where
  lost := Bijection.refl Lost
  added := Bijection.refl Added
  freed := Bijection.refl Freed
  residual := Bijection.refl Residual

end LocalReceiptRenaming

/-- Bijective namespace change for every historical identifier carried by the
finite receipt calculus.  Semantic fields such as source kind, version,
price, hypotheses, audit subject, observer occupancy, residual text and
nonclaim text are not renamed away. -/
structure ReceiptRenaming where
  packageIds : Bijection PackageId PackageId
  extensionIds : Bijection ExtensionId ExtensionId
  sourceIds : Bijection SourceId SourceId
  resourceIds : Bijection ResourceId ResourceId
  bridgeIds : Bijection BridgeId BridgeId
  auditIds : Bijection AuditId AuditId
  residualIds : Bijection ResidualId ResidualId
  nonclaimIds : Bijection NonclaimId NonclaimId

namespace ReceiptRenaming

def identity : ReceiptRenaming where
  packageIds := Bijection.refl PackageId
  extensionIds := Bijection.refl ExtensionId
  sourceIds := Bijection.refl SourceId
  resourceIds := Bijection.refl ResourceId
  bridgeIds := Bijection.refl BridgeId
  auditIds := Bijection.refl AuditId
  residualIds := Bijection.refl ResidualId
  nonclaimIds := Bijection.refl NonclaimId

end ReceiptRenaming

/-- A one-package receipt presentation equivalence.  Histories are transported
by mapping entries in order; history preservation is derived later. -/
structure ReceiptPresentationEquiv
    (source : TheoryPackage α) (target : TheoryPackage β)
    (Lost₁ Added₁ Freed₁ Residual₁
     Lost₂ Added₂ Freed₂ Residual₂ : Type) where
  packageEquiv : PackagePresentationEquiv source target
  «renaming» : ReceiptRenaming
  localRenaming :
    LocalReceiptRenaming Lost₁ Added₁ Freed₁ Residual₁
      Lost₂ Added₂ Freed₂ Residual₂
  packageId_transport :
    «renaming».packageIds.toFun source.packageId = target.packageId

/-- A single item presentation and receipt namespace used coherently on both
ends of a package extension.  This is the primitive input to BBR-T7. -/
structure SourcePreservingPresentationEquiv
    (source₁ target₁ : TheoryPackage α)
    (source₂ target₂ : TheoryPackage β)
    (Lost₁ Added₁ Freed₁ Residual₁
     Lost₂ Added₂ Freed₂ Residual₂ : Type) where
  itemEquiv : Bijection α β
  sourceSeed_transport :
    ∀ x, source₂.seed (itemEquiv.toFun x) ↔ source₁.seed x
  sourceClosure_transport :
    ∀ (s : α → Prop) (x : α),
      source₂.closure (itemEquiv.transport s) (itemEquiv.toFun x) ↔
        source₁.closure s x
  targetSeed_transport :
    ∀ x, target₂.seed (itemEquiv.toFun x) ↔ target₁.seed x
  targetClosure_transport :
    ∀ (s : α → Prop) (x : α),
      target₂.closure (itemEquiv.transport s) (itemEquiv.toFun x) ↔
        target₁.closure s x
  «renaming» : ReceiptRenaming
  localRenaming :
    LocalReceiptRenaming Lost₁ Added₁ Freed₁ Residual₁
      Lost₂ Added₂ Freed₂ Residual₂
  sourcePackageId_transport :
    «renaming».packageIds.toFun source₁.packageId = source₂.packageId
  targetPackageId_transport :
    «renaming».packageIds.toFun target₁.packageId = target₂.packageId

namespace SourcePreservingPresentationEquiv

/-- The source-side package equivalence derived from primitive fields. -/
def sourcePackageEquiv
    (equiv : SourcePreservingPresentationEquiv source₁ target₁ source₂ target₂
      Lost₁ Added₁ Freed₁ Residual₁ Lost₂ Added₂ Freed₂ Residual₂) :
    PackagePresentationEquiv source₁ source₂ where
  itemEquiv := equiv.itemEquiv
  seed_transport := equiv.sourceSeed_transport
  closure_transport := equiv.sourceClosure_transport

/-- The target-side package equivalence derived from primitive fields. -/
def targetPackageEquiv
    (equiv : SourcePreservingPresentationEquiv source₁ target₁ source₂ target₂
      Lost₁ Added₁ Freed₁ Residual₁ Lost₂ Added₂ Freed₂ Residual₂) :
    PackagePresentationEquiv target₁ target₂ where
  itemEquiv := equiv.itemEquiv
  seed_transport := equiv.targetSeed_transport
  closure_transport := equiv.targetClosure_transport

end SourcePreservingPresentationEquiv

/-- Transport the four extensional Paper-1 receipt coordinates. -/
def transportLocalReceipt
    («renaming» : LocalReceiptRenaming
      Lost₁ Added₁ Freed₁ Residual₁ Lost₂ Added₂ Freed₂ Residual₂)
    (receipt : LocalReceipt Lost₁ Added₁ Freed₁ Residual₁) :
    LocalReceipt Lost₂ Added₂ Freed₂ Residual₂ where
  lost := receipt.lost.map «renaming».lost.toFun
  added := receipt.added.map «renaming».added.toFun
  freed := receipt.freed.map «renaming».freed.toFun
  residual := receipt.residual.map «renaming».residual.toFun

/-- Identifier renaming preserves every semantic source field. -/
def transportSourceEntry («renaming» : ReceiptRenaming)
    (entry : SourceEntry) : SourceEntry where
  sourceId := «renaming».sourceIds.toFun entry.sourceId
  sourceKind := entry.sourceKind
  version := entry.version
  subject := entry.subject
  disposition := entry.disposition

/-- Identifier renaming preserves allocation, spend and disposition. -/
def transportBudgetEntry («renaming» : ReceiptRenaming)
    (entry : BudgetEntry) : BudgetEntry where
  resourceId := «renaming».resourceIds.toFun entry.resourceId
  allocation := entry.allocation
  spend := entry.spend
  disposition := entry.disposition

/-- Payment price and mode are preserved; only the resource namespace moves. -/
def transportPaymentEntry («renaming» : ReceiptRenaming)
    (entry : PaymentEntry) : PaymentEntry where
  mode := entry.mode
  price := entry.price
  budget := transportBudgetEntry «renaming» entry.budget

/-- Bridge hypotheses and losses are semantic data and remain unchanged. -/
def transportBridgeEntry («renaming» : ReceiptRenaming)
    (entry : BridgeEntry) : BridgeEntry where
  bridgeId := «renaming».bridgeIds.toFun entry.bridgeId
  sourcePackage := «renaming».packageIds.toFun entry.sourcePackage
  targetPackage := «renaming».packageIds.toFun entry.targetPackage
  addedHypotheses := entry.addedHypotheses
  lostHypotheses := entry.lostHypotheses
  disposition := entry.disposition

/-- Audit subject and source location survive presentation change. -/
def transportAuditEntry («renaming» : ReceiptRenaming)
    (entry : AuditEntry) : AuditEntry where
  auditId := «renaming».auditIds.toFun entry.auditId
  subject := entry.subject
  sourceLocation := entry.sourceLocation
  disposition := entry.disposition

/-- Residual identity may be renamed; its subject and status may not. -/
def transportResidualEntry («renaming» : ReceiptRenaming)
    (entry : ResidualEntry) : ResidualEntry where
  residualId := «renaming».residualIds.toFun entry.residualId
  subject := entry.subject
  disposition := entry.disposition

/-- Nonclaim identity may be renamed; its statement may not. -/
def transportNonclaimEntry («renaming» : ReceiptRenaming)
    (entry : NonclaimEntry) : NonclaimEntry where
  nonclaimId := «renaming».nonclaimIds.toFun entry.nonclaimId
  statement := entry.statement

@[simp] theorem transportSourceEntry_kind
    («renaming» : ReceiptRenaming) (entry : SourceEntry) :
    (transportSourceEntry «renaming» entry).sourceKind = entry.sourceKind := rfl

@[simp] theorem transportSourceEntry_version
    («renaming» : ReceiptRenaming) (entry : SourceEntry) :
    (transportSourceEntry «renaming» entry).version = entry.version := rfl

@[simp] theorem transportPaymentEntry_price
    («renaming» : ReceiptRenaming) (entry : PaymentEntry) :
    (transportPaymentEntry «renaming» entry).price = entry.price := rfl

theorem transportAttribution_exact (entry : AttributionEntry) : entry = entry := rfl

/-- Source-witness validity is presentation-invariant. -/
def transportSourceWitness («renaming» : ReceiptRenaming)
    {entry : SourceEntry} (witness : SourceWitness entry) :
    SourceWitness (transportSourceEntry «renaming» entry) where
  accepted := witness.accepted
  versionNamed := witness.versionNamed
  subjectNamed := witness.subjectNamed

/-- Payment validity ignores resource spelling and is therefore preserved. -/
theorem transportPaymentEntry_valid («renaming» : ReceiptRenaming)
    (entry : PaymentEntry) :
    PaymentEntry.Valid (transportPaymentEntry «renaming» entry) ↔
      PaymentEntry.Valid entry := by
  cases entry with
  | mk mode price budget =>
      cases mode <;>
        simp [PaymentEntry.Valid, transportPaymentEntry, transportBudgetEntry]

/-- Proof-carrying payment transport. -/
def transportPaymentWitness («renaming» : ReceiptRenaming)
    {entry : PaymentEntry} (witness : PaymentWitness entry) :
    PaymentWitness (transportPaymentEntry «renaming» entry) where
  valid := (transportPaymentEntry_valid «renaming» entry).mpr witness.valid

/-- Bridge acceptance survives namespace change. -/
def transportBridgeWitness («renaming» : ReceiptRenaming)
    {entry : BridgeEntry} (witness : BridgeWitness entry) :
    BridgeWitness (transportBridgeEntry «renaming» entry) where
  accepted := witness.accepted

/-- Audit acceptance and its named-location obligations survive. -/
def transportAuditWitness («renaming» : ReceiptRenaming)
    {entry : AuditEntry} (witness : AuditWitness entry) :
    AuditWitness (transportAuditEntry «renaming» entry) where
  accepted := witness.accepted
  subjectNamed := witness.subjectNamed
  sourceLocated := witness.sourceLocated

/-- Well-formed residual lists survive identifier renaming. -/
def transportResidualWitness («renaming» : ReceiptRenaming)
    {entries : List ResidualEntry} (witness : ResidualWitness entries) :
    ResidualWitness (entries.map (transportResidualEntry «renaming»)) where
  allStatused := by
    intro entry hEntry
    rcases List.mem_map.mp hEntry with ⟨old, hOld, hEq⟩
    subst entry
    exact witness.allStatused old hOld

/-- Explicit nonclaim lists survive identifier renaming. -/
def transportNonclaimWitness («renaming» : ReceiptRenaming)
    {entries : List NonclaimEntry} (witness : NonclaimWitness entries) :
    NonclaimWitness (entries.map (transportNonclaimEntry «renaming»)) where
  allExplicit := by
    intro entry hEntry
    rcases List.mem_map.mp hEntry with ⟨old, hOld, hEq⟩
    subst entry
    exact witness.allExplicit old hOld

/-- A proof-bearing gate is transported by renaming identifiers while retaining
all substantive obligations. -/
def transportPurchaseGate («renaming» : ReceiptRenaming)
    (gate : PurchaseGate) : PurchaseGate where
  kind := gate.kind
  timing := gate.timing
  prospective := gate.prospective
  provisionEntry := gate.provisionEntry
  provisionWitness := gate.provisionWitness
  sourceEntry := transportSourceEntry «renaming» gate.sourceEntry
  sourceWitness := transportSourceWitness «renaming» gate.sourceWitness
  independenceEntry := gate.independenceEntry
  independenceWitness := gate.independenceWitness
  paymentEntry := transportPaymentEntry «renaming» gate.paymentEntry
  paymentWitness := transportPaymentWitness «renaming» gate.paymentWitness
  bridgeEntry := transportBridgeEntry «renaming» gate.bridgeEntry
  bridgeWitness := transportBridgeWitness «renaming» gate.bridgeWitness
  auditEntry := transportAuditEntry «renaming» gate.auditEntry
  auditWitness := transportAuditWitness «renaming» gate.auditWitness
  attributionEntry := gate.attributionEntry
  attributionWitness := gate.attributionWitness
  residuals := gate.residuals.map (transportResidualEntry «renaming»)
  residualWitness := transportResidualWitness «renaming» gate.residualWitness
  nonclaims := gate.nonclaims.map (transportNonclaimEntry «renaming»)
  nonclaimWitness := transportNonclaimWitness «renaming» gate.nonclaimWitness

/-- Transport one enriched receipt without erasing any non-identifier field. -/
def transportEnrichedReceipt
    (itemEquiv : Bijection Item₁ Item₂)
    (localRenaming : LocalReceiptRenaming
      Lost₁ Added₁ Freed₁ Residual₁ Lost₂ Added₂ Freed₂ Residual₂)
    («renaming» : ReceiptRenaming)
    (receipt : EnrichedReceipt Item₁ Lost₁ Added₁ Freed₁ Residual₁) :
    EnrichedReceipt Item₂ Lost₂ Added₂ Freed₂ Residual₂ where
  item := itemEquiv.toFun receipt.item
  «local» := transportLocalReceipt localRenaming receipt.local
  sources := receipt.sources.map (transportSourceEntry «renaming»)
  price := receipt.price
  bridges := receipt.bridges.map (transportBridgeEntry «renaming»)
  audits := receipt.audits.map (transportAuditEntry «renaming»)
  timing := receipt.timing
  disposition := receipt.disposition
  attribution := receipt.attribution
  historicalResiduals :=
    receipt.historicalResiduals.map (transportResidualEntry «renaming»)
  nonclaims := receipt.nonclaims.map (transportNonclaimEntry «renaming»)

/-- Transport a complete finite history in its original order. -/
def transportHistoricalReceipt
    (itemEquiv : Bijection Item₁ Item₂)
    (localRenaming : LocalReceiptRenaming
      Lost₁ Added₁ Freed₁ Residual₁ Lost₂ Added₂ Freed₂ Residual₂)
    («renaming» : ReceiptRenaming)
    (history : HistoricalReceipt Item₁ Lost₁ Added₁ Freed₁ Residual₁) :
    HistoricalReceipt Item₂ Lost₂ Added₂ Freed₂ Residual₂ where
  steps := history.steps.map
    (transportEnrichedReceipt itemEquiv localRenaming «renaming»)

@[simp] theorem transportHistoricalReceipt_length
    (itemEquiv : Bijection Item₁ Item₂)
    (localRenaming : LocalReceiptRenaming
      Lost₁ Added₁ Freed₁ Residual₁ Lost₂ Added₂ Freed₂ Residual₂)
    («renaming» : ReceiptRenaming)
    (history : HistoricalReceipt Item₁ Lost₁ Added₁ Freed₁ Residual₁) :
    (transportHistoricalReceipt itemEquiv localRenaming «renaming» history).steps.length =
      history.steps.length := by
  simp [transportHistoricalReceipt]

/-- Every historical occurrence has a transported occurrence. -/
theorem transportHistoricalOccurrence
    (itemEquiv : Bijection Item₁ Item₂)
    (localRenaming : LocalReceiptRenaming
      Lost₁ Added₁ Freed₁ Residual₁ Lost₂ Added₂ Freed₂ Residual₂)
    («renaming» : ReceiptRenaming)
    {receipt : EnrichedReceipt Item₁ Lost₁ Added₁ Freed₁ Residual₁}
    {history : HistoricalReceipt Item₁ Lost₁ Added₁ Freed₁ Residual₁}
    (hOccurs : HistoricalReceipt.Occurs receipt history) :
    HistoricalReceipt.Occurs
      (transportEnrichedReceipt itemEquiv localRenaming «renaming» receipt)
      (transportHistoricalReceipt itemEquiv localRenaming «renaming» history) := by
  unfold HistoricalReceipt.Occurs transportHistoricalReceipt
  exact List.mem_map_of_mem
    (f := transportEnrichedReceipt itemEquiv localRenaming «renaming») hOccurs

/-- Prefix extension of histories is preserved by presentation transport. -/
theorem transportHistoricalExtension
    (itemEquiv : Bijection Item₁ Item₂)
    (localRenaming : LocalReceiptRenaming
      Lost₁ Added₁ Freed₁ Residual₁ Lost₂ Added₂ Freed₂ Residual₂)
    («renaming» : ReceiptRenaming)
    {old newer : HistoricalReceipt Item₁ Lost₁ Added₁ Freed₁ Residual₁}
    (hExtends : HistoricalReceipt.Extends old newer) :
    HistoricalReceipt.Extends
      (transportHistoricalReceipt itemEquiv localRenaming «renaming» old)
      (transportHistoricalReceipt itemEquiv localRenaming «renaming» newer) := by
  rcases hExtends with ⟨suffix, hSuffix⟩
  refine ⟨suffix.map (transportEnrichedReceipt itemEquiv localRenaming «renaming»), ?_⟩
  simp [transportHistoricalReceipt, hSuffix, List.map_append]

/-- Transport a package extension using only derived freeness invariance. -/
def transportPackageExtension
    (equiv : SourcePreservingPresentationEquiv source₁ target₁ source₂ target₂
      Lost₁ Added₁ Freed₁ Residual₁ Lost₂ Added₂ Freed₂ Residual₂)
    (extension : PackageExtension source₁ target₁) :
    PackageExtension source₂ target₂ where
  extensionId := equiv.renaming.extensionIds.toFun extension.extensionId
  preservesFree := by
    intro y hy
    let x := equiv.itemEquiv.invFun y
    have hxy : equiv.itemEquiv.toFun x = y := by
      exact equiv.itemEquiv.right_inv y
    have hSource₂ : Free source₂ (equiv.itemEquiv.toFun x) := by
      rw [hxy]
      exact hy
    have hSource₁ : Free source₁ x :=
      (equiv.sourcePackageEquiv.free_iff x).mp hSource₂
    have hTarget₁ : Free target₁ x := extension.preservesFree x hSource₁
    have hTarget₂ : Free target₂ (equiv.itemEquiv.toFun x) :=
      (equiv.targetPackageEquiv.free_iff x).mpr hTarget₁
    rw [hxy] at hTarget₂
    exact hTarget₂

/-- Transport a verified purchase constructor and every proof-bearing gate. -/
def transportVerifiedPurchase
    (equiv : SourcePreservingPresentationEquiv source₁ target₁ source₂ target₂
      Lost₁ Added₁ Freed₁ Residual₁ Lost₂ Added₂ Freed₂ Residual₂)
    (purchase : VerifiedPurchase source₁ target₁ x) :
    VerifiedPurchase source₂ target₂ (equiv.itemEquiv.toFun x) := by
  cases purchase with
  | semantic witness =>
      exact .semantic {
        extension := transportPackageExtension equiv witness.extension
        notFreeBefore := by
          intro hFree
          exact witness.notFreeBefore
            ((equiv.sourcePackageEquiv.free_iff x).mp hFree)
        freeAfter := (equiv.targetPackageEquiv.free_iff x).mpr witness.freeAfter
        gate := transportPurchaseGate equiv.renaming witness.gate
        correctKind := witness.correctKind }
  | enablement witness =>
      exact .enablement {
        extension := transportPackageExtension equiv witness.extension
        capabilityName := witness.capabilityName
        capabilityNamed := witness.capabilityNamed
        availableBefore := witness.availableBefore
        availableAfter := witness.availableAfter
        notAvailableBefore := witness.notAvailableBefore
        availableAfterProof := witness.availableAfterProof
        gate := transportPurchaseGate equiv.renaming witness.gate
        correctKind := witness.correctKind }
  | recognition witness =>
      exact .recognition {
        extension := transportPackageExtension equiv witness.extension
        recognizedBefore := witness.recognizedBefore
        recognizedAfter := witness.recognizedAfter
        notRecognizedBefore := witness.notRecognizedBefore
        recognizedAfterProof := witness.recognizedAfterProof
        gate := transportPurchaseGate equiv.renaming witness.gate
        correctKind := witness.correctKind }

/-- Purchase kind is invariant under structural presentation transport. -/
@[simp] theorem transportVerifiedPurchase_kind
    (equiv : SourcePreservingPresentationEquiv source₁ target₁ source₂ target₂
      Lost₁ Added₁ Freed₁ Residual₁ Lost₂ Added₂ Freed₂ Residual₂)
    (purchase : VerifiedPurchase source₁ target₁ x) :
    (transportVerifiedPurchase equiv purchase).kind = purchase.kind := by
  cases purchase <;> rfl

/-- The transported purchase gate is exactly the fieldwise-renamed gate. -/
@[simp] theorem transportVerifiedPurchase_gate
    (equiv : SourcePreservingPresentationEquiv source₁ target₁ source₂ target₂
      Lost₁ Added₁ Freed₁ Residual₁ Lost₂ Added₂ Freed₂ Residual₂)
    (purchase : VerifiedPurchase source₁ target₁ x) :
    (transportVerifiedPurchase equiv purchase).gate =
      transportPurchaseGate equiv.renaming purchase.gate := by
  cases purchase <;> rfl

/-- Transport a proof-bearing purchase receipt.  The result is a new verified
purchase whose gate is tied to the correspondingly renamed historical entry. -/
def transportVerifiedPurchaseReceipt
    (equiv : SourcePreservingPresentationEquiv source₁ target₁ source₂ target₂
      Lost₁ Added₁ Freed₁ Residual₁ Lost₂ Added₂ Freed₂ Residual₂)
    (record : VerifiedPurchaseReceipt source₁ target₁ x
      Lost₁ Added₁ Freed₁ Residual₁) :
    VerifiedPurchaseReceipt source₂ target₂ (equiv.itemEquiv.toFun x)
      Lost₂ Added₂ Freed₂ Residual₂ where
  purchase := transportVerifiedPurchase equiv record.purchase
  receipt := transportEnrichedReceipt equiv.itemEquiv equiv.localRenaming
    equiv.renaming record.receipt
  itemMatches := congrArg equiv.itemEquiv.toFun record.itemMatches
  sourceRecorded := by
    simpa [transportEnrichedReceipt, transportVerifiedPurchase_gate] using
      (List.mem_map_of_mem (f := transportSourceEntry equiv.renaming)
        record.sourceRecorded)
  priceMatches := by
    simpa [transportEnrichedReceipt, transportVerifiedPurchase_gate,
      transportPurchaseGate, transportPaymentEntry] using record.priceMatches
  bridgeRecorded := by
    simpa [transportEnrichedReceipt, transportVerifiedPurchase_gate] using
      (List.mem_map_of_mem (f := transportBridgeEntry equiv.renaming)
        record.bridgeRecorded)
  auditRecorded := by
    simpa [transportEnrichedReceipt, transportVerifiedPurchase_gate] using
      (List.mem_map_of_mem (f := transportAuditEntry equiv.renaming)
        record.auditRecorded)
  timingMatches := by
    simpa [transportEnrichedReceipt, transportVerifiedPurchase_gate,
      transportPurchaseGate] using record.timingMatches
  attributionMatches := by
    simpa [transportEnrichedReceipt, transportVerifiedPurchase_gate,
      transportPurchaseGate] using record.attributionMatches
  residualsMatch := by
    have h := congrArg
      (List.map (transportResidualEntry equiv.renaming)) record.residualsMatch
    simpa [transportEnrichedReceipt, transportVerifiedPurchase_gate,
      transportPurchaseGate] using h
  nonclaimsMatch := by
    have h := congrArg
      (List.map (transportNonclaimEntry equiv.renaming)) record.nonclaimsMatch
    simpa [transportEnrichedReceipt, transportVerifiedPurchase_gate,
      transportPurchaseGate] using h
  acceptedDisposition := by
    simpa [transportEnrichedReceipt] using record.acceptedDisposition

end BeforeBirds
