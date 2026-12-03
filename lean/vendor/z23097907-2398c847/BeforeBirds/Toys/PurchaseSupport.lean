import BeforeBirds.HistoricalReceipt

/-! Shared exact data for the Phase-2 purchase-gate toys. -/
namespace BeforeBirds.Toys.PurchaseSupport

open BeforeBirds

inductive Item where
  | base
  | extra
  deriving Repr, DecidableEq, BEq

def identityClosure : PredicateClosure Item where
  apply := fun seed x => seed x
  extensive := by
    intro seed x hx
    exact hx
  monotone := by
    intro seed target hst x hx
    exact hst x hx
  idempotent := by
    intro seed x
    rfl

def topClosure : PredicateClosure Item where
  apply := fun _ _ => True
  extensive := by
    intro seed x hx
    trivial
  monotone := by
    intro seed target hst x hx
    trivial
  idempotent := by
    intro seed x
    constructor <;> intro h <;> trivial

def baseSeed : Item → Prop
  | .base => True
  | .extra => False

def sourcePackage : TheoryPackage Item where
  packageId := 200
  name := "phase2-source"
  seed := baseSeed
  closure := identityClosure
  internalStep := fun _ _ => False

def targetPackage : TheoryPackage Item where
  packageId := 201
  name := "phase2-target"
  seed := baseSeed
  closure := topClosure
  internalStep := fun _ _ => False

theorem extra_not_free_source : ¬ Free sourcePackage .extra := by
  intro h
  exact h

theorem extra_free_target : Free targetPackage .extra := by
  trivial

def extension : PackageExtension sourcePackage targetPackage where
  extensionId := 200
  preservesFree := by
    intro x hx
    trivial

def provisionEntry : ProvisionEntry where
  mode := .openExternalProvision
  description := "declared external provision"
  disposition := .accepted

def provisionWitness : ProvisionWitness provisionEntry where
  accepted := rfl
  descriptionNamed := by decide

def sourceEntry : SourceEntry where
  sourceId := 200
  sourceKind := .external
  version := "v1"
  subject := "extra capability"
  disposition := .accepted

def sourceWitness : SourceWitness sourceEntry where
  accepted := rfl
  versionNamed := by decide
  subjectNamed := by decide

def independenceEntry : IndependenceEntry where
  independenceSensitive := false
  independentRootsCertified := false

def independenceWitness : IndependenceWitness independenceEntry where
  valid := Or.inl rfl

def paidPrice : PriceProfile where
  sourceAccess := 1
  auditCost := 1

def paidBudget : BudgetEntry where
  resourceId := 200
  allocation := 2
  spend := 2
  disposition := .accepted

def paidPayment : PaymentEntry where
  mode := .paid
  price := paidPrice
  budget := paidBudget

def paidPaymentWitness : PaymentWitness paidPayment where
  valid := by decide

def zeroBudget : BudgetEntry where
  resourceId := 201
  allocation := 0
  spend := 0
  disposition := .accepted

def zeroPayment : PaymentEntry where
  mode := .certifiedZeroCost
  price := PriceProfile.zero
  budget := zeroBudget

def zeroPaymentWitness : PaymentWitness zeroPayment where
  valid := by decide

def bridgeEntry : BridgeEntry where
  bridgeId := 200
  sourcePackage := 200
  targetPackage := 201
  addedHypotheses := ["declared provision"]
  lostHypotheses := []
  disposition := .accepted

def bridgeWitness : BridgeWitness bridgeEntry where
  accepted := rfl

def auditEntry : AuditEntry where
  auditId := 200
  subject := "phase2 purchase gate"
  sourceLocation := "BBR-M03"
  disposition := .accepted

def auditWitness : AuditWitness auditEntry where
  accepted := rfl
  subjectNamed := by decide
  sourceLocated := by decide

def internalAttribution : AttributionEntry where
  executor := "declared executor"
  observer := none
  observerCost := 0
  hiddenExecutor := false

def internalAttributionWitness : AttributionWitness internalAttribution where
  executorNamed := by decide
  noHiddenExecutor := rfl
  observerAccounted := Or.inl rfl

def observedAttribution : AttributionEntry where
  executor := "declared executor"
  observer := some "declared observer"
  observerCost := 1
  hiddenExecutor := false

def observedAttributionWitness : AttributionWitness observedAttribution where
  executorNamed := by decide
  noHiddenExecutor := rfl
  observerAccounted := Or.inr ⟨"declared observer", rfl⟩

def residuals : List ResidualEntry :=
  [{ residualId := 200, subject := "scope remains finite", disposition := .accepted }]

def residualWitness : ResidualWitness residuals where
  allStatused := by
    intro entry hEntry
    simp [residuals] at hEntry
    subst entry
    unfold ResidualEntry.WellFormed
    decide

def nonclaims : List NonclaimEntry :=
  [{ nonclaimId := 200, statement := "mode witness does not establish every other purchase mode" }]

def nonclaimWitness : NonclaimWitness nonclaims where
  allExplicit := by
    intro entry hEntry
    simp [nonclaims] at hEntry
    subst entry
    unfold NonclaimEntry.WellFormed
    decide

/-- Reuse the accepted Phase-2 gate data with a separately witnessed
payment entry.  Phase-3 toys use this to compare lawful routes that differ only
in their price profile. -/
def gateWithPayment
    (kind : PurchaseKind)
    (payment : PaymentEntry)
    (paymentWitness : PaymentWitness payment) : PurchaseGate where
  kind := kind
  timing := .prospective
  prospective := rfl
  provisionEntry := provisionEntry
  provisionWitness := provisionWitness
  sourceEntry := sourceEntry
  sourceWitness := sourceWitness
  independenceEntry := independenceEntry
  independenceWitness := independenceWitness
  paymentEntry := payment
  paymentWitness := paymentWitness
  bridgeEntry := bridgeEntry
  bridgeWitness := bridgeWitness
  auditEntry := auditEntry
  auditWitness := auditWitness
  attributionEntry := internalAttribution
  attributionWitness := internalAttributionWitness
  residuals := residuals
  residualWitness := residualWitness
  nonclaims := nonclaims
  nonclaimWitness := nonclaimWitness

def standardGate (kind : PurchaseKind) : PurchaseGate where
  kind := kind
  timing := .prospective
  prospective := rfl
  provisionEntry := provisionEntry
  provisionWitness := provisionWitness
  sourceEntry := sourceEntry
  sourceWitness := sourceWitness
  independenceEntry := independenceEntry
  independenceWitness := independenceWitness
  paymentEntry := paidPayment
  paymentWitness := paidPaymentWitness
  bridgeEntry := bridgeEntry
  bridgeWitness := bridgeWitness
  auditEntry := auditEntry
  auditWitness := auditWitness
  attributionEntry := internalAttribution
  attributionWitness := internalAttributionWitness
  residuals := residuals
  residualWitness := residualWitness
  nonclaims := nonclaims
  nonclaimWitness := nonclaimWitness

def semanticWitness : SemanticPurchaseWitness sourcePackage targetPackage .extra where
  extension := extension
  notFreeBefore := extra_not_free_source
  freeAfter := extra_free_target
  gate := standardGate .semantic
  correctKind := rfl

def enablementWitness : EnablementPurchaseWitness sourcePackage targetPackage .extra where
  extension := extension
  capabilityName := "run capability"
  capabilityNamed := by decide
  availableBefore := False
  availableAfter := True
  notAvailableBefore := by intro h; exact h
  availableAfterProof := True.intro
  gate := standardGate .operationalEnablement
  correctKind := rfl

def recognitionWitness : RecognitionModeWitness sourcePackage targetPackage .extra where
  extension := extension
  recognizedBefore := False
  recognizedAfter := True
  notRecognizedBefore := by intro h; exact h
  recognizedAfterProof := True.intro
  gate := standardGate .recognition
  correctKind := rfl

def baseAttempt (kind : PurchaseKind) : PurchaseAttempt where
  kind := kind
  timing := .prospective
  admittedSeed := true
  reachableGenerator := false
  openExternalProvision := false
  sourceNamed := true
  sourceAccepted := true
  independenceSensitive := false
  independentRootsCertified := false
  commonOrigin := false
  behavioralNovelty := false
  bridgeAccepted := true
  auditAccepted := true
  executorNamed := true
  hiddenExecutor := false
  observerCostPositive := false
  observerNamed := false
  priceIsZero := false
  paid := true
  certifiedZeroCost := false
  residualsStatused := true
  nonclaimsAccounted := true
  notFreeBefore := false
  freeAfter := false
  notAvailableBefore := false
  availableAfter := false
  notRecognizedBefore := false
  recognizedAfter := false

theorem baseAttempt_common (kind : PurchaseKind) :
    PurchaseAttempt.CommonGateSatisfied (baseAttempt kind) := by
  refine {
    prospective := rfl
    provision := Or.inl rfl
    sourceNamed := rfl
    sourceAccepted := rfl
    independenceWhenRequired := ?_
    bridgeAccepted := rfl
    auditAccepted := rfl
    executorNamed := rfl
    noHiddenExecutor := rfl
    observerAccounted := Or.inl rfl
    paymentAccounted := Or.inl ⟨rfl, rfl⟩
    residualsStatused := rfl
    nonclaimsAccounted := rfl }
  intro h
  exact Bool.noConfusion h

end BeforeBirds.Toys.PurchaseSupport
