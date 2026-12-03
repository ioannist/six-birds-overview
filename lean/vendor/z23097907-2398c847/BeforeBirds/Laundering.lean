import BeforeBirds.Presentation

/-!
# Purchase laundering and the presentation-invariant genealogy theorem

The current projection of a receipt is intentionally weaker than its
historical genealogy.  BBR-T7 proves that lawful structural presentation
transport preserves both package-relative freeness and every proof-bearing
receipt coordinate; current-output agreement alone cannot supply that result.
-/
namespace BeforeBirds

inductive LaunderingKind where
  | definition
  | lens
  | carrier
  | source
  | retrospective
  | cost
  | observer
  | grade
  | residual
  | version
  | recognition
  | historyDeletion
  deriving Repr, DecidableEq, BEq

/-- The current use-facing receipt view deliberately omits genealogy. -/
structure CurrentReceiptView
    (Item Lost Added Freed Residual : Type) where
  item : Item
  «local» : LocalReceipt Lost Added Freed Residual
  disposition : CurrentDisposition

/-- Forget source, price, audit, attribution and residual history. -/
def currentReceiptView
    (receipt : EnrichedReceipt Item Lost Added Freed Residual) :
    CurrentReceiptView Item Lost Added Freed Residual where
  item := receipt.item
  «local» := receipt.local
  disposition := receipt.disposition

/-- A finite semantic snapshot of every historical field that Phase 5 protects.
Identifier spelling is included here because this view is used only to detect
same-presentation countermodels.  Lawful cross-presentation transport uses the
bijections in `ReceiptRenaming` instead. -/
structure GenealogySignature where
  sourceIds : List SourceId
  sourceKinds : List SourceKind
  sourceVersions : List String
  sourceSubjects : List String
  sourceDispositions : List CurrentDisposition
  price : PriceProfile
  bridgeIds : List BridgeId
  bridgeSourcePackages : List PackageId
  bridgeTargetPackages : List PackageId
  bridgeAddedHypotheses : List (List String)
  bridgeLostHypotheses : List (List String)
  bridgeDispositions : List CurrentDisposition
  auditIds : List AuditId
  auditSubjects : List String
  auditLocations : List String
  auditDispositions : List CurrentDisposition
  timing : ReceiptTiming
  executor : String
  observer : Option String
  observerCost : Nat
  hiddenExecutor : Bool
  residualIds : List ResidualId
  residualSubjects : List String
  residualDispositions : List CurrentDisposition
  nonclaimIds : List NonclaimId
  nonclaimStatements : List String
  deriving Repr, DecidableEq, BEq

/-- Complete finite genealogy projection for one receipt event. -/
def genealogySignature
    (receipt : EnrichedReceipt Item Lost Added Freed Residual) :
    GenealogySignature where
  sourceIds := receipt.sources.map SourceEntry.sourceId
  sourceKinds := receipt.sources.map SourceEntry.sourceKind
  sourceVersions := receipt.sources.map SourceEntry.version
  sourceSubjects := receipt.sources.map SourceEntry.subject
  sourceDispositions := receipt.sources.map SourceEntry.disposition
  price := receipt.price
  bridgeIds := receipt.bridges.map BridgeEntry.bridgeId
  bridgeSourcePackages := receipt.bridges.map BridgeEntry.sourcePackage
  bridgeTargetPackages := receipt.bridges.map BridgeEntry.targetPackage
  bridgeAddedHypotheses := receipt.bridges.map BridgeEntry.addedHypotheses
  bridgeLostHypotheses := receipt.bridges.map BridgeEntry.lostHypotheses
  bridgeDispositions := receipt.bridges.map BridgeEntry.disposition
  auditIds := receipt.audits.map AuditEntry.auditId
  auditSubjects := receipt.audits.map AuditEntry.subject
  auditLocations := receipt.audits.map AuditEntry.sourceLocation
  auditDispositions := receipt.audits.map AuditEntry.disposition
  timing := receipt.timing
  executor := receipt.attribution.executor
  observer := receipt.attribution.observer
  observerCost := receipt.attribution.observerCost
  hiddenExecutor := receipt.attribution.hiddenExecutor
  residualIds := receipt.historicalResiduals.map ResidualEntry.residualId
  residualSubjects := receipt.historicalResiduals.map ResidualEntry.subject
  residualDispositions := receipt.historicalResiduals.map ResidualEntry.disposition
  nonclaimIds := receipt.nonclaims.map NonclaimEntry.nonclaimId
  nonclaimStatements := receipt.nonclaims.map NonclaimEntry.statement

/-- Exact same-presentation genealogy preservation. -/
def PreservesExactGenealogy
    (original candidate : EnrichedReceipt Item Lost Added Freed Residual) : Prop :=
  genealogySignature candidate = genealogySignature original

/-- A laundering witness retains the current view but changes the protected
historical signature. -/
structure PurchaseLaunderingWitness
    (original candidate : EnrichedReceipt Item Lost Added Freed Residual) : Prop where
  sameCurrentView : currentReceiptView candidate = currentReceiptView original
  genealogyChanged : ¬ PreservesExactGenealogy original candidate

/-- Historical deletion is distinct from changing one receipt field. -/
def DeletesHistoricalOccurrence
    (receipt : EnrichedReceipt Item Lost Added Freed Residual)
    (old candidate : HistoricalReceipt Item Lost Added Freed Residual) : Prop :=
  HistoricalReceipt.Occurs receipt old ∧
    ¬ HistoricalReceipt.Occurs receipt candidate

variable {α β : Type} {source₁ target₁ : TheoryPackage α} {source₂ target₂ : TheoryPackage β}
  {x : α} {Lost₁ Added₁ Freed₁ Residual₁ Lost₂ Added₂ Freed₂ Residual₂ : Type}

/-- Full theorem conclusion.  Every field is derived from primitive structural
transport; no field below appears in the definition of
`SourcePreservingPresentationEquiv`. -/
structure NoPurchaseLaunderingConclusion
    (equiv : SourcePreservingPresentationEquiv source₁ target₁ source₂ target₂
      Lost₁ Added₁ Freed₁ Residual₁ Lost₂ Added₂ Freed₂ Residual₂)
    (record : VerifiedPurchaseReceipt source₁ target₁ x
      Lost₁ Added₁ Freed₁ Residual₁)
    (history : HistoricalReceipt α Lost₁ Added₁ Freed₁ Residual₁) : Prop where
  sourceFreeness :
    ∀ item, Free source₁ item ↔ Free source₂ (equiv.itemEquiv.toFun item)
  targetFreeness :
    ∀ item, Free target₁ item ↔ Free target₂ (equiv.itemEquiv.toFun item)
  transportedPurchaseOccurs :
    HistoricalReceipt.Occurs
      (transportVerifiedPurchaseReceipt equiv record).receipt
      (transportHistoricalReceipt equiv.itemEquiv equiv.localRenaming
        equiv.renaming history)
  historyLengthPreserved :
    (transportHistoricalReceipt equiv.itemEquiv equiv.localRenaming
      equiv.renaming history).steps.length = history.steps.length
  purchaseKindPreserved :
    (transportVerifiedPurchaseReceipt equiv record).purchase.kind =
      record.purchase.kind
  sourceKindPreserved :
    (transportVerifiedPurchaseReceipt equiv record).purchase.gate.sourceEntry.sourceKind =
      record.purchase.gate.sourceEntry.sourceKind
  sourceVersionPreserved :
    (transportVerifiedPurchaseReceipt equiv record).purchase.gate.sourceEntry.version =
      record.purchase.gate.sourceEntry.version
  sourceSubjectPreserved :
    (transportVerifiedPurchaseReceipt equiv record).purchase.gate.sourceEntry.subject =
      record.purchase.gate.sourceEntry.subject
  sourceDispositionPreserved :
    (transportVerifiedPurchaseReceipt equiv record).purchase.gate.sourceEntry.disposition =
      record.purchase.gate.sourceEntry.disposition
  pricePreserved :
    (transportVerifiedPurchaseReceipt equiv record).receipt.price =
      record.receipt.price
  paymentModePreserved :
    (transportVerifiedPurchaseReceipt equiv record).purchase.gate.paymentEntry.mode =
      record.purchase.gate.paymentEntry.mode
  allocationPreserved :
    (transportVerifiedPurchaseReceipt equiv record).purchase.gate.paymentEntry.budget.allocation =
      record.purchase.gate.paymentEntry.budget.allocation
  spendPreserved :
    (transportVerifiedPurchaseReceipt equiv record).purchase.gate.paymentEntry.budget.spend =
      record.purchase.gate.paymentEntry.budget.spend
  bridgeAddedHypothesesPreserved :
    (transportVerifiedPurchaseReceipt equiv record).purchase.gate.bridgeEntry.addedHypotheses =
      record.purchase.gate.bridgeEntry.addedHypotheses
  bridgeLostHypothesesPreserved :
    (transportVerifiedPurchaseReceipt equiv record).purchase.gate.bridgeEntry.lostHypotheses =
      record.purchase.gate.bridgeEntry.lostHypotheses
  auditSubjectPreserved :
    (transportVerifiedPurchaseReceipt equiv record).purchase.gate.auditEntry.subject =
      record.purchase.gate.auditEntry.subject
  auditLocationPreserved :
    (transportVerifiedPurchaseReceipt equiv record).purchase.gate.auditEntry.sourceLocation =
      record.purchase.gate.auditEntry.sourceLocation
  timingPreserved :
    (transportVerifiedPurchaseReceipt equiv record).receipt.timing =
      record.receipt.timing
  dispositionPreserved :
    (transportVerifiedPurchaseReceipt equiv record).receipt.disposition =
      record.receipt.disposition
  executorPreserved :
    (transportVerifiedPurchaseReceipt equiv record).receipt.attribution.executor =
      record.receipt.attribution.executor
  observerPreserved :
    (transportVerifiedPurchaseReceipt equiv record).receipt.attribution.observer =
      record.receipt.attribution.observer
  observerCostPreserved :
    (transportVerifiedPurchaseReceipt equiv record).receipt.attribution.observerCost =
      record.receipt.attribution.observerCost
  hiddenExecutorPreserved :
    (transportVerifiedPurchaseReceipt equiv record).receipt.attribution.hiddenExecutor =
      record.receipt.attribution.hiddenExecutor
  residualsPreserved :
    (transportVerifiedPurchaseReceipt equiv record).receipt.historicalResiduals =
      record.receipt.historicalResiduals.map
        (transportResidualEntry equiv.renaming)
  nonclaimsPreserved :
    (transportVerifiedPurchaseReceipt equiv record).receipt.nonclaims =
      record.receipt.nonclaims.map
        (transportNonclaimEntry equiv.renaming)

/-- BBR-T7 — No-Purchase-Laundering Law.

A source-preserving structural presentation change transports current freeness
and the complete proof-bearing purchase genealogy together.  The theorem is
derived from item, seed, closure and namespace transport; neither freeness nor
purchase preservation is assumed by the equivalence record. -/
theorem BBR_T7_no_purchase_laundering
    (equiv : SourcePreservingPresentationEquiv source₁ target₁ source₂ target₂
      Lost₁ Added₁ Freed₁ Residual₁ Lost₂ Added₂ Freed₂ Residual₂)
    (record : VerifiedPurchaseReceipt source₁ target₁ x
      Lost₁ Added₁ Freed₁ Residual₁)
    (history : HistoricalReceipt α Lost₁ Added₁ Freed₁ Residual₁)
    (hOccurs : HistoricalReceipt.Occurs record.receipt history) :
    NoPurchaseLaunderingConclusion equiv record history := by
  refine {
    sourceFreeness := ?_
    targetFreeness := ?_
    transportedPurchaseOccurs := ?_
    historyLengthPreserved := ?_
    purchaseKindPreserved := by
      exact transportVerifiedPurchase_kind equiv record.purchase
    sourceKindPreserved := by
      simp [transportVerifiedPurchaseReceipt, transportPurchaseGate,
        transportSourceEntry]
    sourceVersionPreserved := by
      simp [transportVerifiedPurchaseReceipt, transportPurchaseGate,
        transportSourceEntry]
    sourceSubjectPreserved := by
      simp [transportVerifiedPurchaseReceipt, transportPurchaseGate,
        transportSourceEntry]
    sourceDispositionPreserved := by
      simp [transportVerifiedPurchaseReceipt, transportPurchaseGate,
        transportSourceEntry]
    pricePreserved := rfl
    paymentModePreserved := by
      simp [transportVerifiedPurchaseReceipt, transportPurchaseGate,
        transportPaymentEntry]
    allocationPreserved := by
      simp [transportVerifiedPurchaseReceipt, transportPurchaseGate,
        transportPaymentEntry, transportBudgetEntry]
    spendPreserved := by
      simp [transportVerifiedPurchaseReceipt, transportPurchaseGate,
        transportPaymentEntry, transportBudgetEntry]
    bridgeAddedHypothesesPreserved := by
      simp [transportVerifiedPurchaseReceipt, transportPurchaseGate,
        transportBridgeEntry]
    bridgeLostHypothesesPreserved := by
      simp [transportVerifiedPurchaseReceipt, transportPurchaseGate,
        transportBridgeEntry]
    auditSubjectPreserved := by
      simp [transportVerifiedPurchaseReceipt, transportPurchaseGate,
        transportAuditEntry]
    auditLocationPreserved := by
      simp [transportVerifiedPurchaseReceipt, transportPurchaseGate,
        transportAuditEntry]
    timingPreserved := rfl
    dispositionPreserved := rfl
    executorPreserved := rfl
    observerPreserved := rfl
    observerCostPreserved := rfl
    hiddenExecutorPreserved := rfl
    residualsPreserved := rfl
    nonclaimsPreserved := rfl }
  · intro item
    exact (equiv.sourcePackageEquiv.free_iff item).symm
  · intro item
    exact (equiv.targetPackageEquiv.free_iff item).symm
  · exact transportHistoricalOccurrence equiv.itemEquiv equiv.localRenaming
      equiv.renaming hOccurs
  · exact transportHistoricalReceipt_length equiv.itemEquiv equiv.localRenaming
      equiv.renaming history

/-- The occurrence clause alone: lawful presentation transport cannot delete a
historically recorded verified purchase event. -/
theorem no_historical_purchase_erasure_under_presentation
    (equiv : SourcePreservingPresentationEquiv source₁ target₁ source₂ target₂
      Lost₁ Added₁ Freed₁ Residual₁ Lost₂ Added₂ Freed₂ Residual₂)
    (record : VerifiedPurchaseReceipt source₁ target₁ x
      Lost₁ Added₁ Freed₁ Residual₁)
    (history : HistoricalReceipt α Lost₁ Added₁ Freed₁ Residual₁)
    (hOccurs : HistoricalReceipt.Occurs record.receipt history) :
    HistoricalReceipt.Occurs
      (transportVerifiedPurchaseReceipt equiv record).receipt
      (transportHistoricalReceipt equiv.itemEquiv equiv.localRenaming
        equiv.renaming history) :=
  (BBR_T7_no_purchase_laundering equiv record history hOccurs).transportedPurchaseOccurs

end BeforeBirds
