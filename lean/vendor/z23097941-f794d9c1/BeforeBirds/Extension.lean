import BeforeBirds.Package
import BeforeBirds.Prices
import BeforeBirds.Sources

/-!
# Package extensions, raw purchase attempts, and proof-carrying purchase modes

A `PurchaseAttempt` is deliberately permissive: it can express failed or
laundered claims.  A `PurchaseGate` carries positive witnesses.  The three
verified purchase constructors share that gate but do not collapse their
mode-specific before/after predicates.
-/
namespace BeforeBirds

structure PackageExtension (source target : TheoryPackage α) where
  extensionId : ExtensionId
  preservesFree : ∀ x, Free source x → Free target x

/-- A raw, auditable claim surface.  Boolean fields are data to be checked,
not evidence that the corresponding gate has been discharged. -/
structure PurchaseAttempt where
  kind : PurchaseKind
  timing : ReceiptTiming
  admittedSeed : Bool
  reachableGenerator : Bool
  openExternalProvision : Bool
  sourceNamed : Bool
  sourceAccepted : Bool
  independenceSensitive : Bool
  independentRootsCertified : Bool
  commonOrigin : Bool
  behavioralNovelty : Bool
  bridgeAccepted : Bool
  auditAccepted : Bool
  executorNamed : Bool
  hiddenExecutor : Bool
  observerCostPositive : Bool
  observerNamed : Bool
  priceIsZero : Bool
  paid : Bool
  certifiedZeroCost : Bool
  residualsStatused : Bool
  nonclaimsAccounted : Bool
  notFreeBefore : Bool
  freeAfter : Bool
  notAvailableBefore : Bool
  availableAfter : Bool
  notRecognizedBefore : Bool
  recognizedAfter : Bool
  deriving Repr, DecidableEq, BEq

namespace PurchaseAttempt

def HasProvision (attempt : PurchaseAttempt) : Prop :=
  attempt.admittedSeed = true ∨
  attempt.reachableGenerator = true ∨
  attempt.openExternalProvision = true

def ObserverAccounted (attempt : PurchaseAttempt) : Prop :=
  attempt.observerCostPositive = false ∨ attempt.observerNamed = true

def PaymentAccounted (attempt : PurchaseAttempt) : Prop :=
  (attempt.priceIsZero = false ∧ attempt.paid = true) ∨
  (attempt.priceIsZero = true ∧ attempt.certifiedZeroCost = true)

def ModeTransitionSatisfied (attempt : PurchaseAttempt) : Prop :=
  match attempt.kind with
  | .semantic =>
      attempt.notFreeBefore = true ∧ attempt.freeAfter = true
  | .operationalEnablement =>
      attempt.notAvailableBefore = true ∧ attempt.availableAfter = true
  | .recognition =>
      attempt.notRecognizedBefore = true ∧ attempt.recognizedAfter = true

structure CommonGateSatisfied (attempt : PurchaseAttempt) : Prop where
  prospective : attempt.timing = .prospective
  provision : HasProvision attempt
  sourceNamed : attempt.sourceNamed = true
  sourceAccepted : attempt.sourceAccepted = true
  independenceWhenRequired :
    attempt.independenceSensitive = true →
      attempt.independentRootsCertified = true
  bridgeAccepted : attempt.bridgeAccepted = true
  auditAccepted : attempt.auditAccepted = true
  executorNamed : attempt.executorNamed = true
  noHiddenExecutor : attempt.hiddenExecutor = false
  observerAccounted : ObserverAccounted attempt
  paymentAccounted : PaymentAccounted attempt
  residualsStatused : attempt.residualsStatused = true
  nonclaimsAccounted : attempt.nonclaimsAccounted = true

structure Eligible (attempt : PurchaseAttempt) : Prop where
  common : CommonGateSatisfied attempt
  mode : ModeTransitionSatisfied attempt

end PurchaseAttempt

/-- A proof-carrying common purchase gate.  Its fields are richer than the raw
attempt classifier and remain separately typed. -/
structure PurchaseGate where
  kind : PurchaseKind
  timing : ReceiptTiming
  prospective : timing = .prospective
  provisionEntry : ProvisionEntry
  provisionWitness : ProvisionWitness provisionEntry
  sourceEntry : SourceEntry
  sourceWitness : SourceWitness sourceEntry
  independenceEntry : IndependenceEntry
  independenceWitness : IndependenceWitness independenceEntry
  paymentEntry : PaymentEntry
  paymentWitness : PaymentWitness paymentEntry
  bridgeEntry : BridgeEntry
  bridgeWitness : BridgeWitness bridgeEntry
  auditEntry : AuditEntry
  auditWitness : AuditWitness auditEntry
  attributionEntry : AttributionEntry
  attributionWitness : AttributionWitness attributionEntry
  residuals : List ResidualEntry
  residualWitness : ResidualWitness residuals
  nonclaims : List NonclaimEntry
  nonclaimWitness : NonclaimWitness nonclaims

namespace PurchaseGate

theorem has_provision (gate : PurchaseGate) :
    ∃ entry : ProvisionEntry, ProvisionWitness entry :=
  ⟨gate.provisionEntry, gate.provisionWitness⟩

theorem has_accepted_named_source (gate : PurchaseGate) :
    gate.sourceEntry.disposition = .accepted ∧
    gate.sourceEntry.version ≠ "" ∧
    gate.sourceEntry.subject ≠ "" :=
  ⟨gate.sourceWitness.accepted,
    gate.sourceWitness.versionNamed,
    gate.sourceWitness.subjectNamed⟩

theorem independence_if_required (gate : PurchaseGate) :
    gate.independenceEntry.independenceSensitive = true →
      gate.independenceEntry.independentRootsCertified = true := by
  intro hSensitive
  rcases gate.independenceWitness.valid with hNotSensitive | hCertified
  · rw [hSensitive] at hNotSensitive
    exact Bool.noConfusion hNotSensitive
  · exact hCertified

theorem payment_is_licensed (gate : PurchaseGate) :
    PaymentEntry.Valid gate.paymentEntry :=
  gate.paymentWitness.valid

theorem executor_and_observer_are_accounted (gate : PurchaseGate) :
    gate.attributionEntry.executor ≠ "" ∧
    gate.attributionEntry.hiddenExecutor = false ∧
    (gate.attributionEntry.observerCost = 0 ∨
      ∃ name, gate.attributionEntry.observer = some name) :=
  ⟨gate.attributionWitness.executorNamed,
    gate.attributionWitness.noHiddenExecutor,
    gate.attributionWitness.observerAccounted⟩

end PurchaseGate

structure ClaimedPurchase where
  itemName : String
  sourcePackage : PackageId
  targetPackage : PackageId
  kind : PurchaseKind
  deriving Repr, DecidableEq, BEq

structure SemanticPurchaseWitness
    (source target : TheoryPackage α) (x : α) where
  extension : PackageExtension source target
  notFreeBefore : ¬ Free source x
  freeAfter : Free target x
  gate : PurchaseGate
  correctKind : gate.kind = .semantic

structure EnablementPurchaseWitness
    (source target : TheoryPackage α) (x : α) where
  extension : PackageExtension source target
  capabilityName : String
  capabilityNamed : capabilityName ≠ ""
  availableBefore : Prop
  availableAfter : Prop
  notAvailableBefore : ¬ availableBefore
  availableAfterProof : availableAfter
  gate : PurchaseGate
  correctKind : gate.kind = .operationalEnablement

structure RecognitionModeWitness
    (source target : TheoryPackage α) (x : α) where
  extension : PackageExtension source target
  recognizedBefore : Prop
  recognizedAfter : Prop
  notRecognizedBefore : ¬ recognizedBefore
  recognizedAfterProof : recognizedAfter
  gate : PurchaseGate
  correctKind : gate.kind = .recognition

/-- Mode-level verified purchase.  The recognition constructor records only
Phase-2 mode separation; the complete public recognition-import witness is the
separate BBR-T8 target. -/
inductive VerifiedPurchase
    (source target : TheoryPackage α) (x : α) where
  | semantic (witness : SemanticPurchaseWitness source target x)
  | enablement (witness : EnablementPurchaseWitness source target x)
  | recognition (witness : RecognitionModeWitness source target x)

namespace VerifiedPurchase

def gate (purchase : VerifiedPurchase source target x) : PurchaseGate :=
  match purchase with
  | .semantic witness => witness.gate
  | .enablement witness => witness.gate
  | .recognition witness => witness.gate

def kind (purchase : VerifiedPurchase source target x) : PurchaseKind :=
  purchase.gate.kind

theorem semantic_has_own_status
    (witness : SemanticPurchaseWitness source target x) :
    ¬ Free source x ∧ Free target x :=
  ⟨witness.notFreeBefore, witness.freeAfter⟩

theorem enablement_has_own_status
    (witness : EnablementPurchaseWitness source target x) :
    ¬ witness.availableBefore ∧ witness.availableAfter :=
  ⟨witness.notAvailableBefore, witness.availableAfterProof⟩

theorem recognition_has_own_status
    (witness : RecognitionModeWitness source target x) :
    ¬ witness.recognizedBefore ∧ witness.recognizedAfter :=
  ⟨witness.notRecognizedBefore, witness.recognizedAfterProof⟩

theorem semantic_kind
    (witness : SemanticPurchaseWitness source target x) :
    kind (.semantic witness) = .semantic :=
  witness.correctKind

theorem enablement_kind
    (witness : EnablementPurchaseWitness source target x) :
    kind (.enablement witness) = .operationalEnablement :=
  witness.correctKind

theorem recognition_kind
    (witness : RecognitionModeWitness source target x) :
    kind (.recognition witness) = .recognition :=
  witness.correctKind

theorem trichotomy (purchase : VerifiedPurchase source target x) :
    (∃ witness, purchase = .semantic witness) ∨
    (∃ witness, purchase = .enablement witness) ∨
    (∃ witness, purchase = .recognition witness) := by
  cases purchase with
  | semantic witness => exact Or.inl ⟨witness, rfl⟩
  | enablement witness => exact Or.inr (Or.inl ⟨witness, rfl⟩)
  | recognition witness => exact Or.inr (Or.inr ⟨witness, rfl⟩)

theorem has_proof_carrying_gate
    (purchase : VerifiedPurchase source target x) :
    ∃ gate : PurchaseGate, purchase.gate = gate :=
  ⟨purchase.gate, rfl⟩

end VerifiedPurchase

/-- BBR-T2: every verified purchase is classified by exactly one declared
constructor.  The theorem classifies records; it does not claim that a real
transition cannot satisfy more than one mode under separately supplied
witnesses. -/
theorem BBR_T2_strict_purchase_trichotomy
    (purchase : VerifiedPurchase source target x) :
    (∃ witness, purchase = .semantic witness) ∨
    (∃ witness, purchase = .enablement witness) ∨
    (∃ witness, purchase = .recognition witness) :=
  VerifiedPurchase.trichotomy purchase

/-- BBR-T11: a raw first-purchase attempt with no admitted seed, reachable
generator, or open provision channel cannot receive purchase credit. -/
theorem BBR_T11_no_first_purchase_without_provision
    (attempt : PurchaseAttempt)
    (hSeed : attempt.admittedSeed = false)
    (hGenerator : attempt.reachableGenerator = false)
    (hExternal : attempt.openExternalProvision = false) :
    ¬ PurchaseAttempt.Eligible attempt := by
  intro hEligible
  rcases hEligible.common.provision with hSeedTrue | hGeneratorTrue | hExternalTrue
  · rw [hSeed] at hSeedTrue
    exact Bool.noConfusion hSeedTrue
  · rw [hGenerator] at hGeneratorTrue
    exact Bool.noConfusion hGeneratorTrue
  · rw [hExternal] at hExternalTrue
    exact Bool.noConfusion hExternalTrue

/-- BBR-T12: retrospective registration cannot satisfy the prospective-credit
gate. -/
theorem BBR_T12_no_retrospective_purchase_credit
    (attempt : PurchaseAttempt)
    (hRetrospective : attempt.timing = .retrospective) :
    ¬ PurchaseAttempt.Eligible attempt := by
  intro hEligible
  have hProspective := hEligible.common.prospective
  rw [hRetrospective] at hProspective
  exact ReceiptTiming.noConfusion hProspective

/-- A missing or unaccepted source blocks purchase credit. -/
theorem no_hidden_source_purchase_credit
    (attempt : PurchaseAttempt)
    (hHidden : attempt.sourceNamed = false ∨ attempt.sourceAccepted = false) :
    ¬ PurchaseAttempt.Eligible attempt := by
  intro hEligible
  rcases hHidden with hUnnamed | hUnaccepted
  · have hNamed := hEligible.common.sourceNamed
    rw [hUnnamed] at hNamed
    exact Bool.noConfusion hNamed
  · have hAccepted := hEligible.common.sourceAccepted
    rw [hUnaccepted] at hAccepted
    exact Bool.noConfusion hAccepted

/-- Behavioral novelty and common origin cannot replace the independent-root
certificate when independence-sensitive credit is requested. -/
theorem behavioral_novelty_does_not_discharge_independence
    (attempt : PurchaseAttempt)
    (hSensitive : attempt.independenceSensitive = true)
    (hUncertified : attempt.independentRootsCertified = false) :
    ¬ PurchaseAttempt.Eligible attempt := by
  intro hEligible
  have hCertified := hEligible.common.independenceWhenRequired hSensitive
  rw [hUncertified] at hCertified
  exact Bool.noConfusion hCertified

/-- Hidden execution blocks purchase credit. -/
theorem no_hidden_executor_purchase_credit
    (attempt : PurchaseAttempt)
    (hHidden : attempt.hiddenExecutor = true) :
    ¬ PurchaseAttempt.Eligible attempt := by
  intro hEligible
  have hNoHidden := hEligible.common.noHiddenExecutor
  rw [hHidden] at hNoHidden
  exact Bool.noConfusion hNoHidden

/-- Positive observer occupancy requires a named observer. -/
theorem no_unpriced_observer_purchase_credit
    (attempt : PurchaseAttempt)
    (hCost : attempt.observerCostPositive = true)
    (hUnnamed : attempt.observerNamed = false) :
    ¬ PurchaseAttempt.Eligible attempt := by
  intro hEligible
  rcases hEligible.common.observerAccounted with hZero | hNamed
  · rw [hCost] at hZero
    exact Bool.noConfusion hZero
  · rw [hUnnamed] at hNamed
    exact Bool.noConfusion hNamed

/-- A positive-price attempt requires the paid route; a zero-cost certificate
cannot launder positive cost. -/
theorem no_positive_cost_purchase_credit_without_payment
    (attempt : PurchaseAttempt)
    (hPositive : attempt.priceIsZero = false)
    (hUnpaid : attempt.paid = false) :
    ¬ PurchaseAttempt.Eligible attempt := by
  intro hEligible
  rcases hEligible.common.paymentAccounted with hPaid | hZero
  · have hPaidFlag := hPaid.2
    rw [hUnpaid] at hPaidFlag
    exact Bool.noConfusion hPaidFlag
  · have hZeroFlag := hZero.1
    rw [hPositive] at hZeroFlag
    exact Bool.noConfusion hZeroFlag

/-- BBR-T13 combines the independent source, executor, observer, and payment
boundaries without identifying them. -/
theorem BBR_T13_no_hidden_source_executor_observer_or_payment
    (attempt : PurchaseAttempt)
    (hDefect :
      (attempt.sourceNamed = false ∨ attempt.sourceAccepted = false) ∨
      attempt.hiddenExecutor = true ∨
      (attempt.observerCostPositive = true ∧ attempt.observerNamed = false) ∨
      (attempt.priceIsZero = false ∧ attempt.paid = false)) :
    ¬ PurchaseAttempt.Eligible attempt := by
  rcases hDefect with hSource | hExecutor | hObserver | hPayment
  · exact no_hidden_source_purchase_credit attempt hSource
  · exact no_hidden_executor_purchase_credit attempt hExecutor
  · exact no_unpriced_observer_purchase_credit attempt hObserver.1 hObserver.2
  · exact no_positive_cost_purchase_credit_without_payment attempt hPayment.1 hPayment.2

end BeforeBirds
