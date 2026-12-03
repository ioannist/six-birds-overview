import AuditSurvival.Provenance.Ledger

/-!
# Compatible provenance composition
-/

namespace AuditSurvival
namespace Provenance

structure RouteReceipt where
  routeId : String
  item : String
  regime : String
  sourcePackage : PackageId
  targetPackage : PackageId
  ledgers : LedgerBundle
  deriving Repr, DecidableEq

structure CompatiblePair (first second : RouteReceipt) : Prop where
  endpointMatches : first.targetPackage = second.sourcePackage
  itemMatches : first.item = second.item
  regimeMatches : first.regime = second.regime

namespace RouteReceipt

def compose (first second : RouteReceipt)
    (_ : CompatiblePair first second) : RouteReceipt :=
  { routeId := first.routeId ++ ";" ++ second.routeId,
    item := first.item,
    regime := first.regime,
    sourcePackage := first.sourcePackage,
    targetPackage := second.targetPackage,
    ledgers := LedgerBundle.combine first.ledgers second.ledgers }

@[simp] theorem compose_source (first second : RouteReceipt)
    (compatibility : CompatiblePair first second) :
    (compose first second compatibility).sourcePackage = first.sourcePackage := rfl

@[simp] theorem compose_target (first second : RouteReceipt)
    (compatibility : CompatiblePair first second) :
    (compose first second compatibility).targetPackage = second.targetPackage := rfl

/-- All protected receipt ledgers accumulate in chronological order. -/
structure CompositionConclusion (first second : RouteReceipt)
    (compatibility : CompatiblePair first second) where
  composed : RouteReceipt
  sourceEndpoint : composed.sourcePackage = first.sourcePackage
  targetEndpoint : composed.targetPackage = second.targetPackage
  priceAccumulation : composed.ledgers.price =
    PriceProfile.add first.ledgers.price second.ledgers.price
  sourceAccumulation : composed.ledgers.sources =
    first.ledgers.sources ++ second.ledgers.sources
  bridgeAccumulation : composed.ledgers.bridges =
    first.ledgers.bridges ++ second.ledgers.bridges
  auditAccumulation : composed.ledgers.audits =
    first.ledgers.audits ++ second.ledgers.audits
  residualAccumulation : composed.ledgers.residuals =
    first.ledgers.residuals ++ second.ledgers.residuals
  nonclaimAccumulation : composed.ledgers.nonclaims =
    first.ledgers.nonclaims ++ second.ledgers.nonclaims
  historyAccumulation : composed.ledgers.history =
    first.ledgers.history ++ second.ledgers.history

/-- Compatible provenance composition. -/
def compose_accumulates_ledgers (first second : RouteReceipt)
    (compatibility : CompatiblePair first second) :
    CompositionConclusion first second compatibility := by
  exact {
    composed := compose first second compatibility,
    sourceEndpoint := rfl,
    targetEndpoint := rfl,
    priceAccumulation := rfl,
    sourceAccumulation := rfl,
    bridgeAccumulation := rfl,
    auditAccumulation := rfl,
    residualAccumulation := rfl,
    nonclaimAccumulation := rfl,
    historyAccumulation := rfl }

/-- Three compatible legs associate at the ledger level. -/
theorem compose_associative_data
    (a b c : RouteReceipt)
    (hab : CompatiblePair a b)
    (hbc : CompatiblePair b c)
    (hLeft : CompatiblePair (compose a b hab) c)
    (hRight : CompatiblePair a (compose b c hbc)) :
    (compose (compose a b hab) c hLeft).ledgers =
      (compose a (compose b c hbc) hRight).ledgers := by
  simp [compose, LedgerBundle.combine_assoc]

end RouteReceipt

end Provenance
end AuditSurvival
