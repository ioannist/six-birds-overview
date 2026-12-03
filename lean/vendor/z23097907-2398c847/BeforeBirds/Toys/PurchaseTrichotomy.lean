import BeforeBirds.Toys.PurchaseSupport

/-! BBR-M03: three purchase modes and append-only status persistence. -/
namespace BeforeBirds.Toys.PurchaseTrichotomy

open BeforeBirds
open BeforeBirds.Toys.PurchaseSupport

def semanticPurchase : VerifiedPurchase sourcePackage targetPackage .extra :=
  .semantic semanticWitness

def enablementPurchase : VerifiedPurchase sourcePackage targetPackage .extra :=
  .enablement enablementWitness

def recognitionPurchase : VerifiedPurchase sourcePackage targetPackage .extra :=
  .recognition recognitionWitness

theorem semantic_is_semantic : semanticPurchase.kind = .semantic :=
  VerifiedPurchase.semantic_kind semanticWitness

theorem enablement_is_enablement :
    enablementPurchase.kind = .operationalEnablement :=
  VerifiedPurchase.enablement_kind enablementWitness

theorem recognition_is_recognition : recognitionPurchase.kind = .recognition :=
  VerifiedPurchase.recognition_kind recognitionWitness

theorem three_modes_pairwise_distinct :
    semanticPurchase.kind ≠ enablementPurchase.kind ∧
    semanticPurchase.kind ≠ recognitionPurchase.kind ∧
    enablementPurchase.kind ≠ recognitionPurchase.kind := by
  simp [semantic_is_semantic, enablement_is_enablement, recognition_is_recognition]

def semanticAttempt : PurchaseAttempt :=
  { baseAttempt .semantic with
    notFreeBefore := true
    freeAfter := true }

def enablementAttempt : PurchaseAttempt :=
  { baseAttempt .operationalEnablement with
    notAvailableBefore := true
    availableAfter := true }

def recognitionAttempt : PurchaseAttempt :=
  { baseAttempt .recognition with
    notRecognizedBefore := true
    recognizedAfter := true }

theorem semanticAttempt_eligible : PurchaseAttempt.Eligible semanticAttempt := by
  refine ⟨?_, ?_⟩
  · exact { baseAttempt_common .semantic with }
  · simp [PurchaseAttempt.ModeTransitionSatisfied, semanticAttempt, baseAttempt]

theorem enablementAttempt_eligible : PurchaseAttempt.Eligible enablementAttempt := by
  refine ⟨?_, ?_⟩
  · exact { baseAttempt_common .operationalEnablement with }
  · simp [PurchaseAttempt.ModeTransitionSatisfied, enablementAttempt, baseAttempt]

theorem recognitionAttempt_eligible : PurchaseAttempt.Eligible recognitionAttempt := by
  refine ⟨?_, ?_⟩
  · exact { baseAttempt_common .recognition with }
  · simp [PurchaseAttempt.ModeTransitionSatisfied, recognitionAttempt, baseAttempt]

/-- All descriptive mode labels can be present while the proof-bearing common
gates fail. -/
def labelsOnlyAttempt : PurchaseAttempt where
  kind := .semantic
  timing := .prospective
  admittedSeed := false
  reachableGenerator := false
  openExternalProvision := false
  sourceNamed := true
  sourceAccepted := false
  independenceSensitive := false
  independentRootsCertified := false
  commonOrigin := true
  behavioralNovelty := true
  bridgeAccepted := false
  auditAccepted := false
  executorNamed := true
  hiddenExecutor := true
  observerCostPositive := true
  observerNamed := false
  priceIsZero := false
  paid := false
  certifiedZeroCost := true
  residualsStatused := false
  nonclaimsAccounted := false
  notFreeBefore := true
  freeAfter := true
  notAvailableBefore := true
  availableAfter := true
  notRecognizedBefore := true
  recognizedAfter := true

theorem labels_only_not_eligible : ¬ PurchaseAttempt.Eligible labelsOnlyAttempt := by
  exact BBR_T11_no_first_purchase_without_provision labelsOnlyAttempt rfl rfl rfl

def semanticLocal : LocalReceipt Nat Nat Nat Nat where
  lost := []
  added := [1]
  freed := [2]
  residual := [3]

def semanticEnrichedReceipt :
    EnrichedReceipt Item Nat Nat Nat Nat where
  item := .extra
  «local» := semanticLocal
  sources := [sourceEntry]
  price := paidPrice
  bridges := [bridgeEntry]
  audits := [auditEntry]
  timing := .prospective
  disposition := .accepted
  attribution := internalAttribution
  historicalResiduals := residuals
  nonclaims := nonclaims

def semanticPurchaseReceipt :
    VerifiedPurchaseReceipt sourcePackage targetPackage .extra Nat Nat Nat Nat where
  purchase := semanticPurchase
  receipt := semanticEnrichedReceipt
  itemMatches := rfl
  sourceRecorded := by simp [semanticPurchase, semanticWitness, standardGate, semanticEnrichedReceipt, VerifiedPurchase.gate]
  priceMatches := rfl
  bridgeRecorded := by simp [semanticPurchase, semanticWitness, standardGate, semanticEnrichedReceipt, VerifiedPurchase.gate]
  auditRecorded := by simp [semanticPurchase, semanticWitness, standardGate, semanticEnrichedReceipt, VerifiedPurchase.gate]
  timingMatches := rfl
  attributionMatches := rfl
  residualsMatch := rfl
  nonclaimsMatch := rfl
  acceptedDisposition := rfl

theorem semantic_receipt_carries_gate :
    semanticPurchase.gate.sourceEntry ∈ semanticEnrichedReceipt.sources ∧
    semanticEnrichedReceipt.price = semanticPurchase.gate.paymentEntry.price ∧
    semanticPurchase.gate.bridgeEntry ∈ semanticEnrichedReceipt.bridges ∧
    semanticPurchase.gate.auditEntry ∈ semanticEnrichedReceipt.audits :=
  VerifiedPurchaseReceipt.carries_gate_receipts semanticPurchaseReceipt

abbrev Receipt := EnrichedReceipt Nat Nat Nat Nat Nat

def «local» : LocalReceipt Nat Nat Nat Nat where
  lost := [1]
  added := [2]
  freed := [3]
  residual := [4]

def acceptedReceipt : Receipt where
  item := 7
  «local» := «local»
  sources := [sourceEntry]
  price := paidPrice
  bridges := [bridgeEntry]
  audits := [auditEntry]
  timing := .prospective
  disposition := .accepted
  attribution := internalAttribution
  historicalResiduals := residuals
  nonclaims := nonclaims

def initialHistory : HistoricalReceipt Nat Nat Nat Nat Nat where
  steps := [acceptedReceipt]

theorem accepted_occurs_initial :
    HistoricalReceipt.Occurs acceptedReceipt initialHistory := by
  simp [HistoricalReceipt.Occurs, initialHistory]

def revokedHistory : HistoricalReceipt Nat Nat Nat Nat Nat :=
  HistoricalReceipt.appendStatusUpdate initialHistory acceptedReceipt .revoked

theorem accepted_survives_revocation :
    HistoricalReceipt.Occurs acceptedReceipt revokedHistory :=
  HistoricalReceipt.status_update_preserves_old
    initialHistory acceptedReceipt .revoked accepted_occurs_initial

theorem revoked_event_is_added :
    HistoricalReceipt.Occurs (acceptedReceipt.withDisposition .revoked)
      revokedHistory :=
  HistoricalReceipt.status_update_contains_new
    initialHistory acceptedReceipt .revoked

/-- Mutation is the rejected implementation: replacing the old singleton by a
revoked copy loses the accepted occurrence. -/
def mutatedHistory : HistoricalReceipt Nat Nat Nat Nat Nat where
  steps := [acceptedReceipt.withDisposition .revoked]

theorem mutation_loses_accepted_occurrence :
    ¬ HistoricalReceipt.Occurs acceptedReceipt mutatedHistory := by
  intro h
  have heq : acceptedReceipt = acceptedReceipt.withDisposition .revoked := by
    simpa [HistoricalReceipt.Occurs, mutatedHistory] using h
  have hDisposition := congrArg EnrichedReceipt.disposition heq
  simp [acceptedReceipt, EnrichedReceipt.withDisposition] at hDisposition

end BeforeBirds.Toys.PurchaseTrichotomy
