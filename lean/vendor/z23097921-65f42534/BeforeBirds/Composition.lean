import BeforeBirds.Routes

/-!
# Compatible receipt composition

Composition is defined only for endpoint-, item-, and bridge-compatible verified
purchase steps.  The output is a route-level receipt summary and append-only
history extension.  No transitive causation or directionality field is inferred.
-/
namespace BeforeBirds

/-- Exact compatibility required before two verified purchase receipts may be
composed as one route. -/
structure CompatiblePurchasePair
    (first second : VerifiedRouteStep Item Lost Added Freed Residual) : Prop where
  endpointMatches : first.targetPackageId = second.sourcePackageId
  itemMatches : first.item = second.item
  firstBridgeSource :
    first.certificate.purchase.gate.bridgeEntry.sourcePackage = first.sourcePackageId
  firstBridgeTarget :
    first.certificate.purchase.gate.bridgeEntry.targetPackage = first.targetPackageId
  secondBridgeSource :
    second.certificate.purchase.gate.bridgeEntry.sourcePackage = second.sourcePackageId
  secondBridgeTarget :
    second.certificate.purchase.gate.bridgeEntry.targetPackage = second.targetPackageId

/-- The composed bridge contract retains both bridge records and concatenates
only their declared hypothesis ledgers. -/
structure ComposedBridgeContract where
  sourcePackage : PackageId
  intermediatePackage : PackageId
  targetPackage : PackageId
  firstBridge : BridgeEntry
  secondBridge : BridgeEntry
  addedHypotheses : List String
  lostHypotheses : List String

/-- Typed route-level receipt.  It is deliberately not a new one-step
`VerifiedPurchase`: composition records a lawful path without asserting that
its semantic, enablement, or recognition meaning collapses to one constructor. -/
structure ComposedReceipt
    (Item Lost Added Freed Residual : Type) where
  item : Item
  sourcePackageId : PackageId
  intermediatePackageId : PackageId
  targetPackageId : PackageId
  steps : List (VerifiedRouteStep Item Lost Added Freed Residual)
  price : PriceProfile
  sources : List SourceEntry
  bridges : List BridgeEntry
  bridgeContract : ComposedBridgeContract
  audits : List AuditEntry
  residuals : List ResidualEntry
  nonclaims : List NonclaimEntry

namespace VerifiedRouteStep

def bridges (step : VerifiedRouteStep Item Lost Added Freed Residual) : List BridgeEntry :=
  step.certificate.receipt.bridges

def audits (step : VerifiedRouteStep Item Lost Added Freed Residual) : List AuditEntry :=
  step.certificate.receipt.audits

def residuals (step : VerifiedRouteStep Item Lost Added Freed Residual) : List ResidualEntry :=
  step.certificate.receipt.historicalResiduals

def nonclaims (step : VerifiedRouteStep Item Lost Added Freed Residual) : List NonclaimEntry :=
  step.certificate.receipt.nonclaims

end VerifiedRouteStep

/-- Combine two compatible steps without forgetting either step's ledgers. -/
def composeReceipts
    (first second : VerifiedRouteStep Item Lost Added Freed Residual)
    (_ : CompatiblePurchasePair first second) :
    ComposedReceipt Item Lost Added Freed Residual where
  item := first.item
  sourcePackageId := first.sourcePackageId
  intermediatePackageId := first.targetPackageId
  targetPackageId := second.targetPackageId
  steps := [first, second]
  price := PriceProfile.add first.price second.price
  sources := first.certificate.receipt.sources ++ second.certificate.receipt.sources
  bridges := first.bridges ++ second.bridges
  bridgeContract := {
    sourcePackage := first.sourcePackageId
    intermediatePackage := first.targetPackageId
    targetPackage := second.targetPackageId
    firstBridge := first.certificate.purchase.gate.bridgeEntry
    secondBridge := second.certificate.purchase.gate.bridgeEntry
    addedHypotheses :=
      first.certificate.purchase.gate.bridgeEntry.addedHypotheses ++
      second.certificate.purchase.gate.bridgeEntry.addedHypotheses
    lostHypotheses :=
      first.certificate.purchase.gate.bridgeEntry.lostHypotheses ++
      second.certificate.purchase.gate.bridgeEntry.lostHypotheses }
  audits := first.audits ++ second.audits
  residuals := first.residuals ++ second.residuals
  nonclaims := first.nonclaims ++ second.nonclaims

/-- Build the corresponding endpoint-coherent two-step route. -/
def composeTwoStepRoute
    (routeId regimeId : Nat)
    (first second : VerifiedRouteStep Item Lost Added Freed Residual)
    (compatibility : CompatiblePurchasePair first second) :
    PurchaseRoute Item Lost Added Freed Residual where
  routeId := routeId
  regimeId := regimeId
  item := first.item
  sourcePackageId := first.sourcePackageId
  targetPackageId := second.targetPackageId
  steps := [first, second]
  nonempty := by simp
  itemConsistent := by
    intro step hStep
    simp at hStep
    rcases hStep with hFirst | hSecond
    · subst step
      rfl
    · subst step
      exact compatibility.itemMatches.symm
  chain := by
    have hRest : RouteChain Item Lost Added Freed Residual
        first.targetPackageId second.targetPackageId [second] :=
      RouteChain.cons second compatibility.endpointMatches.symm rfl
        (RouteChain.nil second.targetPackageId)
    exact RouteChain.cons first rfl rfl hRest

/-- Append both events, in order, to an existing historical receipt. -/
def appendComposedEvents
    (history : HistoricalReceipt Item Lost Added Freed Residual)
    (first second : VerifiedRouteStep Item Lost Added Freed Residual) :
    HistoricalReceipt Item Lost Added Freed Residual :=
  HistoricalReceipt.appendStep
    (HistoricalReceipt.appendStep history first.certificate.receipt)
    second.certificate.receipt

/-- Complete BBR-T9 conclusion. -/
structure ReceiptCompositionConclusion
    (history : HistoricalReceipt Item Lost Added Freed Residual)
    (first second : VerifiedRouteStep Item Lost Added Freed Residual)
    (compatibility : CompatiblePurchasePair first second) : Type where
  route : PurchaseRoute Item Lost Added Freed Residual
  routeSteps : route.steps = [first, second]
  routeLength : route.routeLength = 2
  routePrice : route.totalPrice = PriceProfile.add first.price second.price
  composed : ComposedReceipt Item Lost Added Freed Residual
  composedSteps : composed.steps = [first, second]
  sourceAncestry :
    composed.sources =
      first.certificate.receipt.sources ++ second.certificate.receipt.sources
  componentwisePrice : composed.price = PriceProfile.add first.price second.price
  bridgeHistory : composed.bridges = first.bridges ++ second.bridges
  auditHistory : composed.audits = first.audits ++ second.audits
  residualHistory : composed.residuals = first.residuals ++ second.residuals
  nonclaimHistory : composed.nonclaims = first.nonclaims ++ second.nonclaims
  sourceEndpoint :
    composed.bridgeContract.sourcePackage = first.sourcePackageId
  intermediateEndpoint :
    composed.bridgeContract.intermediatePackage = first.targetPackageId
  targetEndpoint :
    composed.bridgeContract.targetPackage = second.targetPackageId
  historicalExtension :
    HistoricalReceipt.Extends history (appendComposedEvents history first second)
  firstEventOccurs :
    HistoricalReceipt.Occurs first.certificate.receipt
      (appendComposedEvents history first second)
  secondEventOccurs :
    HistoricalReceipt.Occurs second.certificate.receipt
      (appendComposedEvents history first second)

/-- BBR-T9 — Purchase-Route Composition.

Compatible verified receipts compose by ordered concatenation of ancestry,
bridge, audit, residual, nonclaim, and event histories, with componentwise price
addition.  The theorem does not construct or infer a transitive causal arrow. -/
def BBR_T9_purchase_route_composition
    (history : HistoricalReceipt Item Lost Added Freed Residual)
    (routeId regimeId : Nat)
    (first second : VerifiedRouteStep Item Lost Added Freed Residual)
    (compatibility : CompatiblePurchasePair first second) :
    ReceiptCompositionConclusion history first second compatibility := by
  let route := composeTwoStepRoute routeId regimeId first second compatibility
  let composed := composeReceipts first second compatibility
  refine {
    route := route
    routeSteps := rfl
    routeLength := by simp [route, composeTwoStepRoute, PurchaseRoute.routeLength]
    routePrice := by
      simp [route, composeTwoStepRoute, PurchaseRoute.totalPrice,
        PurchaseRoute.stepPriceSum]
    composed := composed
    composedSteps := rfl
    sourceAncestry := rfl
    componentwisePrice := rfl
    bridgeHistory := rfl
    auditHistory := rfl
    residualHistory := rfl
    nonclaimHistory := rfl
    sourceEndpoint := rfl
    intermediateEndpoint := rfl
    targetEndpoint := rfl
    historicalExtension := ?_
    firstEventOccurs := ?_
    secondEventOccurs := ?_ }
  · refine ⟨[first.certificate.receipt, second.certificate.receipt], ?_⟩
    simp [appendComposedEvents, HistoricalReceipt.appendStep, List.append_assoc]
  · unfold appendComposedEvents
    exact HistoricalReceipt.appendStep_preserves_old
      (HistoricalReceipt.appendStep history first.certificate.receipt)
      second.certificate.receipt first.certificate.receipt
      (HistoricalReceipt.appendStep_contains_new history first.certificate.receipt)
  · unfold appendComposedEvents
    exact HistoricalReceipt.appendStep_contains_new
      (HistoricalReceipt.appendStep history first.certificate.receipt)
      second.certificate.receipt

/-- The stored bridges really name the three endpoints of the composed route. -/
theorem BBR_T9_bridge_endpoints
    (history : HistoricalReceipt Item Lost Added Freed Residual)
    (routeId regimeId : Nat)
    (first second : VerifiedRouteStep Item Lost Added Freed Residual)
    (compatibility : CompatiblePurchasePair first second) :
    let result := BBR_T9_purchase_route_composition history routeId regimeId
      first second compatibility
    result.composed.bridgeContract.firstBridge.sourcePackage =
        result.route.sourcePackageId ∧
    result.composed.bridgeContract.firstBridge.targetPackage =
        result.composed.intermediatePackageId ∧
    result.composed.bridgeContract.secondBridge.sourcePackage =
        result.composed.intermediatePackageId ∧
    result.composed.bridgeContract.secondBridge.targetPackage =
        result.route.targetPackageId := by
  dsimp [BBR_T9_purchase_route_composition, composeReceipts, composeTwoStepRoute]
  exact ⟨compatibility.firstBridgeSource, compatibility.firstBridgeTarget,
    compatibility.secondBridgeSource.trans compatibility.endpointMatches.symm,
    compatibility.secondBridgeTarget⟩

end BeforeBirds
