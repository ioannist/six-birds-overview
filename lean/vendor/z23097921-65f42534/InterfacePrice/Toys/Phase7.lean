import InterfacePrice.ShadowPrice.DualAdapter
import InterfacePrice.Receipts.Holonomy

/-!
# InterfacePrice.Toys.Phase7

Exact finite controls for interface shadow price, purchase capitalization, and
interface purchase holonomy.
-/

namespace InterfacePrice
namespace Toys
namespace Phase7

/-! ## IPC-22: same structural quote, different shadow policies -/

def quoteView : StructuralQuoteView :=
  { goalId := "IP-G5"
    familyId := "IP-CF7"
    minimalCandidateIds :=
      ["base-approximate-interface", "exact-width-repair"]
    costDigests :=
      ["2,1,0,1,0,0,0,0", "3,1,0,0,0,0,0,1"] }

def gradualValue : Nat → Int
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | _ => 2

def delayedValue : Nat → Int
  | 0 => 0
  | 1 => 0
  | 2 => 2
  | _ => 2

def nonconcaveValue : Nat → Int
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 3
  | _ => 3

def gradualPolicy : FiniteBudgetValuePolicy :=
  { policyId := "value-policy-gradual"
    structuralQuoteId := "IP-CF7@eta=1/2"
    budgetAxis := .finalReachedWidth
    maximumBudget := 4
    value := gradualValue
    sourceReceiptId := "IPC-22-policy-A" }

def delayedPolicy : FiniteBudgetValuePolicy :=
  { policyId := "value-policy-delayed"
    structuralQuoteId := "IP-CF7@eta=1/2"
    budgetAxis := .finalReachedWidth
    maximumBudget := 4
    value := delayedValue
    sourceReceiptId := "IPC-22-policy-B" }

def nonconcavePolicy : FiniteBudgetValuePolicy :=
  { policyId := "nonconcave-monotone-value"
    structuralQuoteId := "IP-CF7@eta=1/2"
    budgetAxis := .finalReachedWidth
    maximumBudget := 4
    value := nonconcaveValue
    sourceReceiptId := "IPC-22-nonconcavity" }

def quotePolicyA : QuoteShadowPolicyBundle :=
  { quote := quoteView, policy := gradualPolicy }

def quotePolicyB : QuoteShadowPolicyBundle :=
  { quote := quoteView, policy := delayedPolicy }

/-- Same structural quote, different marginal value at budget zero. -/
theorem IPC_22_same_structural_quote_different_shadow_policy :
    quotePolicyA.quote = quotePolicyB.quote ∧
    InterfaceShadowPrice quotePolicyA.policy 0 = 1 ∧
    InterfaceShadowPrice quotePolicyB.policy 0 = 0 := by
  decide

/-- The quote cannot reconstruct the shadow increment. -/
theorem IPC_22_quote_does_not_determine_shadow_price :
    ¬ DeterminedBy QuoteShadowPolicyBundle.quote
        (fun item => InterfaceShadowPrice item.policy 0) :=
  structuralQuote_does_not_determine_shadowPrice_of_collision
    quotePolicyA quotePolicyB 0 rfl (by decide)

/-- A monotone value sequence may have shadow increments that fall and later
rise.  Diminishing returns requires an extra concavity/submodularity gate. -/
theorem phase7_nondiminishing_shadow_control :
    nonconcavePolicy.value 0 ≤ nonconcavePolicy.value 1 ∧
    nonconcavePolicy.value 1 ≤ nonconcavePolicy.value 2 ∧
    nonconcavePolicy.value 2 ≤ nonconcavePolicy.value 3 ∧
    InterfaceShadowPrice nonconcavePolicy 1 = 0 ∧
    InterfaceShadowPrice nonconcavePolicy 2 = 2 := by
  decide

def sameShadowLeft : ShadowFrontView :=
  { policyId := "same-shadow-left"
    budget := 0
    shadowIncrement := 1
    frontCandidateIds := ["width-route"] }

def sameShadowRight : ShadowFrontView :=
  { policyId := "same-shadow-right"
    budget := 0
    shadowIncrement := 1
    frontCandidateIds := ["residual-route"] }

/-- The reverse non-inference direction: one shadow increment does not recover
the structural Pareto front. -/
theorem IPC_22_shadow_price_does_not_determine_structural_quote :
    ¬ DeterminedBy
        (fun item : ShadowFrontView => (item.budget, item.shadowIncrement))
        ShadowFrontView.frontCandidateIds :=
  shadowIncrement_does_not_determine_structuralFront_of_collision
    sameShadowLeft sameShadowRight rfl (by decide)

/-! ## Explicit selected quote member -/

def phase7Scope : ScopeContract :=
  { scopeId := "phase7-interface-purchase"
    carrierScope := "one exact interface capability"
    fixedCoordinates := ["goal", "candidate universe", "structural cost"]
    varyingCoordinates := ["acquisition route", "realizer", "history"]
    quantifierRegime := .instanceRelative
    metricOrAdapter := "exact current capability identity" }

def phase7Goal : GoalContract :=
  { goalId := "IP-G2-PHASE7"
    name := "Selected universal-composability interface"
    kind := .fixedTopUniversalStochasticComposability
    scope := phase7Scope
    targetAudit := "selected package is exact"
    sourceOwner := "InterfacePrice"
    formalGrade := .kernelVerified }

def phase7Cost : InterfaceCostProfile := fun axis =>
  match axis with
  | .finalReachedWidth => 3
  | .observationHorizon => 1
  | .protocolRounds => 1
  | _ => 0

def phase7Candidate : InterfaceCandidate String :=
  { candidateId := "exact-width-repair"
    moveKind := .sourceHistoryRefinement
    targetPackage := "universal-composability-interface"
    cost := phase7Cost
    sourceReceiptId := "IPC-20/exact-width-repair" }

def phase7Family : CandidateFamilyContract String :=
  { familyId := "IP-CF7-PURCHASE"
    goalContract := phase7Goal
    goalPredicate := fun target => target = "universal-composability-interface"
    admissible := fun _ => True
    candidates := [phase7Candidate]
    costEquivalenceId := "eight-axis-exact-equality"
    completenessStatus :=
      .certifiedComplete "IPC-PHASE7-SELECTION-COMPLETE-01" }

theorem phase7Candidate_is_pareto :
    ParetoMinimalCandidate phase7Family phase7Candidate := by
  refine ⟨by simp [phase7Family], ?_, ?_⟩
  · exact ⟨by simp [phase7Family], trivial, rfl⟩
  · intro other hOther _ hStrict
    have hEq : other = phase7Candidate := by
      simpa [phase7Family] using hOther
    subst other
    exact InterfaceCostProfile.strictlyDominates_irrefl phase7Cost hStrict

def selectedQuote : StructuralInterfaceQuote phase7Family :=
  ⟨phase7Candidate, phase7Candidate_is_pareto⟩

def selectionReceipt : QuoteSelectionReceipt phase7Family :=
  { selectionPolicyId := "select-exact-zero-residual-member"
    selected := selectedQuote
    rejectedAlternativeIds := ["base-approximate-interface"]
    completenessStatus := phase7Family.completenessStatus
    completenessMatches := rfl
    policySourceReceiptId := "phase7-selection-policy-receipt" }

def selectedRoute : SelectedStructuralRoute phase7Family :=
  { routeId := "route-exact-width-repair"
    currentCapabilityId := "universal-composability-interface"
    selection := selectionReceipt }

/-! ## Paper-2 acquisition receipts -/

def externalPrice : _root_.BeforeBirds.PriceProfile :=
  { assumptions := 0
    sourceAccess := 1
    interfaceCost := 3
    apparatusCost := 1
    computation := 0
    auditCost := 0
    maintenance := 0
    observerCost := 1
    residualDebt := 0 }

def internalPrice : _root_.BeforeBirds.PriceProfile :=
  { assumptions := 0
    sourceAccess := 0
    interfaceCost := 3
    apparatusCost := 0
    computation := 1
    auditCost := 1
    maintenance := 1
    observerCost := 0
    residualDebt := 0 }

def externalValuation : AcquisitionValuation :=
  { valuationId := "external-interface-build"
    book := fun _ => externalPrice
    bookingRule := "book width as interface, source/apparatus/observer separately"
    sourceReceiptId := "phase7-external-valuation" }

def internalValuation : AcquisitionValuation :=
  { valuationId := "internal-interface-compilation"
    book := fun _ => internalPrice
    bookingRule := "book width as interface, computation/audit/maintenance separately"
    sourceReceiptId := "phase7-internal-valuation" }

def localInterfaceReceipt : _root_.BeforeBirds.LocalReceipt
    String String String String :=
  { lost := []
    added := ["interface-coordinate"]
    freed := ["universal-composability-capability"]
    residual := ["nonclaims-retained"] }

def sourceExternal : _root_.BeforeBirds.SourceEntry :=
  { sourceId := 101
    sourceKind := .external
    version := "sensor-v1"
    subject := "exact-width interface"
    disposition := .accepted }

def sourceInternal : _root_.BeforeBirds.SourceEntry :=
  { sourceId := 202
    sourceKind := .generated
    version := "compiler-v2"
    subject := "exact-width interface"
    disposition := .accepted }

def bridgeExternal : _root_.BeforeBirds.BridgeEntry :=
  { bridgeId := 301
    sourcePackage := 1
    targetPackage := 2
    addedHypotheses := ["external sensor available"]
    lostHypotheses := []
    disposition := .accepted }

def bridgeInternal : _root_.BeforeBirds.BridgeEntry :=
  { bridgeId := 302
    sourcePackage := 1
    targetPackage := 2
    addedHypotheses := ["compiler and audit available"]
    lostHypotheses := []
    disposition := .accepted }

def auditExternal : _root_.BeforeBirds.AuditEntry :=
  { auditId := 401
    subject := "external interface acquisition"
    sourceLocation := "phase7/external-audit"
    disposition := .accepted }

def auditInternal : _root_.BeforeBirds.AuditEntry :=
  { auditId := 402
    subject := "internal interface acquisition"
    sourceLocation := "phase7/internal-audit"
    disposition := .accepted }

def attributionExternal : _root_.BeforeBirds.AttributionEntry :=
  { executor := "external-builder"
    observer := some "external-observer"
    observerCost := 1
    hiddenExecutor := false }

def attributionInternal : _root_.BeforeBirds.AttributionEntry :=
  { executor := "internal-compiler"
    observer := some "internal-auditor"
    observerCost := 0
    hiddenExecutor := false }

def residualExternal : _root_.BeforeBirds.ResidualEntry :=
  { residualId := 501
    subject := "external-source dependency persists"
    disposition := .accepted }

def residualInternal : _root_.BeforeBirds.ResidualEntry :=
  { residualId := 502
    subject := "maintenance dependency persists"
    disposition := .accepted }

def nonclaimExternal : _root_.BeforeBirds.NonclaimEntry :=
  { nonclaimId := 601
    statement := "external acquisition is not endogenous" }

def nonclaimInternal : _root_.BeforeBirds.NonclaimEntry :=
  { nonclaimId := 602
    statement := "compiled acquisition is not historically free" }

def paper2External : Paper2InterfaceReceipt :=
  { item := "universal-composability-interface"
    «local» := localInterfaceReceipt
    sources := [sourceExternal]
    price := externalPrice
    bridges := [bridgeExternal]
    audits := [auditExternal]
    timing := .prospective
    disposition := .accepted
    attribution := attributionExternal
    historicalResiduals := [residualExternal]
    nonclaims := [nonclaimExternal] }

def paper2Internal : Paper2InterfaceReceipt :=
  { item := "universal-composability-interface"
    «local» := localInterfaceReceipt
    sources := [sourceInternal]
    price := internalPrice
    bridges := [bridgeInternal]
    audits := [auditInternal]
    timing := .prospective
    disposition := .accepted
    attribution := attributionInternal
    historicalResiduals := [residualInternal]
    nonclaims := [nonclaimInternal] }

def historyExternal : Paper2InterfaceHistory :=
  { steps := [paper2External] }

def historyInternal : Paper2InterfaceHistory :=
  { steps := [paper2Internal] }

/-! ## Paper-7 realizer receipt -/

def roleEntry (role : _root_.AuditSurvival.RealizerRole) (actor : String) :
    _root_.AuditSurvival.RealizerEntry :=
  { role := role
    subject := "universal-composability-interface"
    actor := actor
    witness := "phase7-role-witness"
    scope := "phase7-interface-purchase"
    stage := "installed"
    disposition := "accepted"
    sourceRefs := ["phase7-source"]
    auditRefs := ["phase7-audit"] }

def roleEntries : List _root_.AuditSurvival.RealizerEntry :=
  [
    roleEntry .realizes "interface-realizer",
    roleEntry .produces "interface-producer",
    roleEntry .maintains "interface-maintainer",
    roleEntry .repairs "interface-repairer",
    roleEntry .authorizes "interface-authorizer",
    roleEntry .executes "interface-executor",
    roleEntry .observes "interface-observer",
    roleEntry .carries "interface-carrier",
    roleEntry .transports "interface-transporter"
  ]

def relationWitness : _root_.AuditSurvival.Realizer.RealizerRelationWitness :=
  { data :=
      { relationId := "phase7-realization"
        kind := .realization
        subject := "universal-composability-interface"
        actor := "interface-realizer"
        implementation := "compiled-interface-v1"
        specification := "fixed-top universal composability"
        evidenceRef := "phase7-realization-evidence" }
    valid := by decide }

def occurrenceWitness : _root_.AuditSurvival.Realizer.RealizerOccurrenceWitness :=
  { data :=
      { occurrenceId := "phase7-install-occurrence"
        subject := "universal-composability-interface"
        actor := "interface-realizer"
        implementation := "compiled-interface-v1"
        scopeId := "phase7-interface-purchase"
        stage := "installed"
        eventRef := "purchase-interface-exact-width-repair"
        occurred := true
        inScope := true
        onKernel := true }
    valid := by decide }

def realizerGenealogy : _root_.AuditSurvival.Provenance.Genealogy :=
  { sources :=
      [{ sourceId := "phase7-source", version := "v1", root := "Paper2",
         subject := "interface purchase", kind := .external,
         disposition := .accepted }]
    price :=
      { assumption := 0, source := 1, interface := 3, apparatus := 1,
        computation := 0, audit := 0, maintenance := 0, observer := 1,
        residual := 0 }
    bridges := []
    audits := []
    attribution :=
      { executor := "interface-executor", observer := "interface-observer",
        observerCost := 1, hiddenExecutor := false }
    residuals := []
    nonclaims := []
    history :=
      [{ eventId := "purchase-interface-exact-width-repair",
         subject := "universal-composability-interface",
         implementation := "compiled-interface-v1",
         sourceRoot := "Paper2", sourceVersion := "v1",
         disposition := .accepted, stage := 1 }] }

def realizerReceipt : _root_.AuditSurvival.Realizer.RealizerReceipt :=
  { current :=
      { behavior :=
          { subject := "universal-composability-interface"
            behaviorId := "fixed-top-factorization"
            inputSignature := "micro distributions"
            outputSignature := "top distributions" }
        packageId := "interface-price-phase7"
        scopeId := "phase7-interface-purchase"
        currentRealizer := "interface-realizer"
        currentImplementation := "compiled-interface-v1"
        disposition := .accepted }
    enrichment :=
      { relation := relationWitness
        roleEntries := roleEntries
        occurrence := some occurrenceWitness
        realizationMap := "selected quote -> installed interface"
        hostOrCarrier := "finite interface package"
        instrument :=
          { instrumentId := "phase7-interface-instrument"
            owner := "interface-observer"
            interfaceId := "exact-width-repair"
            hidden := false }
        visibility :=
          { visibilityId := "phase7-visibility"
            publicReadout := "universal-composability-interface"
            bridgeRef := "phase7-interface-bridge"
            visible := true }
        sourceOfTruthPolicy := "named accepted source"
        sourceStanding := .externalAccepted
        supportDeclaration := .namedExternal
        budgetPayment :=
          { allocation := realizerGenealogy.price
            spend := realizerGenealogy.price
            mode := .paid
            paymentRef := "phase7-payment" }
        genealogy := realizerGenealogy
        auditRecord :=
          { claimRef := "phase7-interface-purchase"
            evidenceRefs := ["IPC-23", "IPC-24"]
            checkRules := ["selection explicit", "history append-only"]
            checkResults := ["PASS", "PASS"]
            sourceRefs := ["phase7-source"]
            visibilityCheck := "PASS"
            thresholdCheck := "not_applicable"
            circularityCheck := "PASS"
            nonclaims := ["realization does not imply semantic truth"]
            provenance := ["Paper2", "Paper7"] }
        validityWindow :=
          { startStage := 1, endStage := none,
            condition := "declared phase7 scope" }
        transportHistory := ["selected", "purchased", "installed"]
        completeness :=
          .certifiedComplete "phase7-realizer-complete"
            _root_.AuditSurvival.allRealizerRoles } }

def verifiedRealizerReceipt :
    _root_.AuditSurvival.Realizer.VerifiedRealizerReceipt :=
  { receipt := realizerReceipt
    wellFormed := by decide }

/-! ## Joint interface purchases -/

def purchaseExternal : InterfacePurchaseReceipt phase7Family :=
  { currentCapabilityId := "universal-composability-interface"
    selectedRoute := selectedRoute
    acquisitionValuation := externalValuation
    bookedPrice := externalPrice
    bookingMatches := rfl
    paper2Receipt := paper2External
    paper2PriceMatches := rfl
    paper2History := historyExternal
    purchaseOccurs := by
      change paper2External ∈ [paper2External]
      exact List.mem_singleton_self paper2External
    realizerReceipt := verifiedRealizerReceipt
    purchaseEventId := "purchase-interface-exact-width-repair"
    futurePermissions := ["may-refine-source"]
    currentMarginalInterfacePrice := 3 }

def purchaseInternal : InterfacePurchaseReceipt phase7Family :=
  { currentCapabilityId := "universal-composability-interface"
    selectedRoute := selectedRoute
    acquisitionValuation := internalValuation
    bookedPrice := internalPrice
    bookingMatches := rfl
    paper2Receipt := paper2Internal
    paper2PriceMatches := rfl
    paper2History := historyInternal
    purchaseOccurs := by
      change paper2Internal ∈ [paper2Internal]
      exact List.mem_singleton_self paper2Internal
    realizerReceipt := verifiedRealizerReceipt
    purchaseEventId := "purchase-interface-exact-width-repair"
    futurePermissions := ["may-rewrite-operator"]
    currentMarginalInterfacePrice := 3 }

def verifiedPurchaseExternal :
    VerifiedInterfacePurchaseReceipt phase7Family :=
  { receipt := purchaseExternal
    wellFormed := by
      exact ⟨by decide, by decide, by decide, by decide, by decide,
        by decide, rfl, verifiedRealizerReceipt.wellFormed, by decide⟩ }

def capitalizedExternal : InterfaceCapitalization verifiedPurchaseExternal :=
  { compiledCapabilityId := "compiled-universal-composability-interface"
    compiledEventId := "compile-interface-exact-width-repair"
    currentMarginalInterfacePrice := 0
    zeroMarginal := rfl
    compiledEventNamed := by decide }

/-- IPC-23: positive historical interface purchase, zero current marginal
package-extension price, append-only occurrence persistence. -/
theorem IPC_23_interface_purchase_capitalization :
    purchaseExternal.bookedPrice.interfaceCost = 3 ∧
    capitalizedExternal.currentMarginalInterfacePrice = 0 ∧
    _root_.BeforeBirds.HistoricalReceipt.Occurs
      purchaseExternal.paper2Receipt
      (compiledInterfaceHistory purchaseExternal) := by
  exact ⟨rfl, rfl, capitalizedExternal.purchase_occurs_after_compilation⟩

/-- Same structural cost can be booked through different Paper-2 acquisition
valuations. -/
theorem same_structural_quote_different_acquisition_valuation :
    externalValuation.book phase7Cost = externalPrice ∧
    internalValuation.book phase7Cost = internalPrice ∧
    externalPrice.interfaceCost = internalPrice.interfaceCost ∧
    externalPrice ≠ internalPrice ∧
    _root_.BeforeBirds.PriceProfile.simpleTotal externalPrice =
      _root_.BeforeBirds.PriceProfile.simpleTotal internalPrice := by
  decide

/-- The two historical price profiles are Pareto-incomparable. -/
theorem phase7_acquisition_prices_incomparable :
    _root_.BeforeBirds.PriceProfile.Incomparable
      externalPrice internalPrice := by
  decide

/-- IPC-24: same current capability, selected structural route, interface-cost
coordinate, and naive scalar total, but different protected acquisition
history and future permissions. -/
def ipc24Holonomy :
    InterfacePurchaseHolonomy purchaseExternal purchaseInternal :=
  IP_T11C_interface_purchase_holonomy
    purchaseExternal purchaseInternal rfl rfl (by native_decide)

theorem IPC_24_interface_purchase_holonomy :
    purchaseExternal.capabilityView = purchaseInternal.capabilityView ∧
    purchaseExternal.selectedRoute.selection.selected.val.cost =
      purchaseInternal.selectedRoute.selection.selected.val.cost ∧
    purchaseExternal.bookedPrice.interfaceCost =
      purchaseInternal.bookedPrice.interfaceCost ∧
    _root_.BeforeBirds.PriceProfile.simpleTotal purchaseExternal.bookedPrice =
      _root_.BeforeBirds.PriceProfile.simpleTotal purchaseInternal.bookedPrice ∧
    purchaseExternal.acquisitionSignature ≠
      purchaseInternal.acquisitionSignature := by
  exact ⟨rfl, rfl, rfl, rfl, ipc24Holonomy.genealogyDifferent⟩

/-- Complete Phase-7 theorem control bundle. -/
theorem phase7_IP_T10_T11_control_bundle :
    InterfaceShadowPrice gradualPolicy 0 = 1 ∧
    InterfaceShadowPrice delayedPolicy 0 = 0 ∧
    capitalizedExternal.currentMarginalInterfacePrice = 0 ∧
    purchaseExternal.acquisitionSignature ≠
      purchaseInternal.acquisitionSignature := by
  exact ⟨by decide, by decide, rfl, ipc24Holonomy.genealogyDifferent⟩

end Phase7
end Toys
end InterfacePrice
