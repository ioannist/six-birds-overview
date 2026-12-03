import BeforeBirds.Composition

/-!
# Purchase holonomy

Purchase holonomy compares genuinely different lawful extension paths.  It is
not presentation transport of one path: BBR-T7 preserves one genealogy, while
BBR-T10 detects path dependence between two genealogies that reach the same
current endpoint.
-/
namespace BeforeBirds

namespace PurchaseRoute

def bridgeTrail :
    List (VerifiedRouteStep Item Lost Added Freed Residual) → List BridgeId
  | [] => []
  | step :: rest =>
      step.certificate.receipt.bridges.map BridgeEntry.bridgeId ++ bridgeTrail rest

def auditTrail :
    List (VerifiedRouteStep Item Lost Added Freed Residual) → List AuditId
  | [] => []
  | step :: rest =>
      step.certificate.receipt.audits.map AuditEntry.auditId ++ auditTrail rest

def nonclaimTrail :
    List (VerifiedRouteStep Item Lost Added Freed Residual) → List NonclaimId
  | [] => []
  | step :: rest =>
      step.certificate.receipt.nonclaims.map NonclaimEntry.nonclaimId ++ nonclaimTrail rest

end PurchaseRoute

/-- A lawful purchase route together with its currently declared future
extension permissions.  Permissions are historical/path data, not current
package content. -/
structure PurchasePath
    (Item Lost Added Freed Residual : Type) where
  route : PurchaseRoute Item Lost Added Freed Residual
  futurePermissions : List String

/-- Present endpoint data deliberately forgets the route history. -/
structure CurrentEndpointView (Item : Type) where
  item : Item
  targetPackageId : PackageId

/-- Full path genealogy used to diagnose purchase holonomy. -/
structure RouteGenealogySignature where
  sources : List SourceId
  price : PriceProfile
  bridges : List BridgeId
  audits : List AuditId
  residuals : List ResidualId
  nonclaims : List NonclaimId
  futurePermissions : List String
  routeLength : Nat
  deriving Repr, DecidableEq

namespace PurchasePath

def currentEndpoint
    (path : PurchasePath Item Lost Added Freed Residual) :
    CurrentEndpointView Item where
  item := path.route.item
  targetPackageId := path.route.targetPackageId

def genealogy
    (path : PurchasePath Item Lost Added Freed Residual) :
    RouteGenealogySignature where
  sources := PurchaseRoute.sourceTrail path.route.steps
  price := path.route.totalPrice
  bridges := PurchaseRoute.bridgeTrail path.route.steps
  audits := PurchaseRoute.auditTrail path.route.steps
  residuals := PurchaseRoute.residualTrail path.route.steps
  nonclaims := PurchaseRoute.nonclaimTrail path.route.steps
  futurePermissions := path.futurePermissions
  routeLength := path.route.routeLength

end PurchasePath

/-- Classification of the first protected coordinate on which two route
histories may disagree. -/
inductive HolonomyDifference
    (first second : PurchasePath Item Lost Added Freed Residual) : Prop where
  | source
      (different : first.genealogy.sources ≠ second.genealogy.sources)
  | price
      (different : first.genealogy.price ≠ second.genealogy.price)
  | bridge
      (different : first.genealogy.bridges ≠ second.genealogy.bridges)
  | audit
      (different : first.genealogy.audits ≠ second.genealogy.audits)
  | residual
      (different : first.genealogy.residuals ≠ second.genealogy.residuals)
  | nonclaim
      (different : first.genealogy.nonclaims ≠ second.genealogy.nonclaims)
  | futurePermission
      (different : first.genealogy.futurePermissions ≠
        second.genealogy.futurePermissions)
  | routeLength
      (different : first.genealogy.routeLength ≠ second.genealogy.routeLength)

namespace HolonomyDifference

theorem genealogy_ne
    (difference : HolonomyDifference first second) :
    first.genealogy ≠ second.genealogy := by
  intro hEqual
  cases difference with
  | source h => exact h (congrArg RouteGenealogySignature.sources hEqual)
  | price h => exact h (congrArg RouteGenealogySignature.price hEqual)
  | bridge h => exact h (congrArg RouteGenealogySignature.bridges hEqual)
  | audit h => exact h (congrArg RouteGenealogySignature.audits hEqual)
  | residual h => exact h (congrArg RouteGenealogySignature.residuals hEqual)
  | nonclaim h => exact h (congrArg RouteGenealogySignature.nonclaims hEqual)
  | futurePermission h =>
      exact h (congrArg RouteGenealogySignature.futurePermissions hEqual)
  | routeLength h => exact h (congrArg RouteGenealogySignature.routeLength hEqual)

end HolonomyDifference

/-- Two lawful routes exhibit purchase holonomy when their current endpoint is
identical but a protected path coordinate differs. -/
structure PurchaseHolonomy
    (first second : PurchasePath Item Lost Added Freed Residual) : Prop where
  sameCurrentEndpoint : first.currentEndpoint = second.currentEndpoint
  difference : HolonomyDifference first second

namespace PurchaseHolonomy

theorem genealogy_differs
    (holonomy : PurchaseHolonomy first second) :
    first.genealogy ≠ second.genealogy :=
  holonomy.difference.genealogy_ne

end PurchaseHolonomy

/-- Path independence says all declared routes with the same current endpoint
have the same protected genealogy. -/
def GenealogyPathIndependent
    (paths : List (PurchasePath Item Lost Added Freed Residual)) : Prop :=
  ∀ first, first ∈ paths →
    ∀ second, second ∈ paths →
      first.currentEndpoint = second.currentEndpoint →
        first.genealogy = second.genealogy

/-- One holonomy pair in a declared family refutes path independence. -/
theorem holonomy_refutes_path_independence
    (paths : List (PurchasePath Item Lost Added Freed Residual))
    (first second : PurchasePath Item Lost Added Freed Residual)
    (hFirst : first ∈ paths)
    (hSecond : second ∈ paths)
    (holonomy : PurchaseHolonomy first second) :
    ¬ GenealogyPathIndependent paths := by
  intro hIndependent
  have hEqual := hIndependent first hFirst second hSecond
    holonomy.sameCurrentEndpoint
  exact holonomy.genealogy_differs hEqual

/-- BBR-T10 — Purchase Holonomy.

Current endpoint equality does not imply equality of purchase genealogy.  Any
explicit protected-coordinate difference yields purchase holonomy and refutes
path independence on a family containing the two routes. -/
theorem BBR_T10_purchase_holonomy
    (first second : PurchasePath Item Lost Added Freed Residual)
    (hEndpoint : first.currentEndpoint = second.currentEndpoint)
    (difference : HolonomyDifference first second) :
    PurchaseHolonomy first second :=
  ⟨hEndpoint, difference⟩

/-- The direct noncollapse statement. -/
theorem same_current_endpoint_does_not_force_same_genealogy
    (holonomy : PurchaseHolonomy first second) :
    first.currentEndpoint = second.currentEndpoint ∧
      first.genealogy ≠ second.genealogy :=
  ⟨holonomy.sameCurrentEndpoint, holonomy.genealogy_differs⟩

end BeforeBirds
