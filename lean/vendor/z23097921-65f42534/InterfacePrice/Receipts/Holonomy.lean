import InterfacePrice.Receipts.Capitalization
import BeforeBirds.Holonomy

/-! # Interface purchase holonomy -/

universe u

namespace InterfacePrice

/-- Present-facing capability view. -/
structure InterfaceCapabilityView where
  capabilityId : String
  candidateId : String
  deriving Repr, DecidableEq

/-- Protected acquisition coordinates used to diagnose interface purchase
holonomy. -/
structure InterfaceAcquisitionSignature where
  sources : List _root_.BeforeBirds.SourceEntry
  price : _root_.BeforeBirds.PriceProfile
  bridges : List _root_.BeforeBirds.BridgeEntry
  audits : List _root_.BeforeBirds.AuditEntry
  residuals : List _root_.BeforeBirds.ResidualEntry
  nonclaims : List _root_.BeforeBirds.NonclaimEntry
  futurePermissions : List String
  historyLength : Nat
  deriving Repr, DecidableEq

namespace InterfacePurchaseReceipt

/-- Present projection used by the holonomy theorem. -/
def capabilityView
    (receipt : InterfacePurchaseReceipt family) : InterfaceCapabilityView :=
  { capabilityId := receipt.currentCapabilityId
    candidateId := receipt.selectedRoute.selection.selected.val.candidateId }

/-- Complete protected acquisition signature. -/
def acquisitionSignature
    (receipt : InterfacePurchaseReceipt family) :
    InterfaceAcquisitionSignature :=
  { sources := receipt.paper2Receipt.sources
    price := receipt.bookedPrice
    bridges := receipt.paper2Receipt.bridges
    audits := receipt.paper2Receipt.audits
    residuals := receipt.paper2Receipt.historicalResiduals
    nonclaims := receipt.paper2Receipt.nonclaims
    futurePermissions := receipt.futurePermissions
    historyLength := receipt.paper2History.steps.length }

end InterfacePurchaseReceipt

/-- Two purchases exhibit interface purchase holonomy when they install the
same current capability through the same structural quote member but have
different protected acquisition signatures. -/
structure InterfacePurchaseHolonomy
    (first second : InterfacePurchaseReceipt family) : Prop where
  sameCurrentCapability : first.capabilityView = second.capabilityView
  sameStructuralCost :
    first.selectedRoute.selection.selected.val.cost =
      second.selectedRoute.selection.selected.val.cost
  genealogyDifferent :
    first.acquisitionSignature ≠ second.acquisitionSignature

namespace InterfacePurchaseHolonomy

/-- Holonomy is exactly a current-view collision with a historical difference. -/
theorem current_equal_history_different
    (holonomy : InterfacePurchaseHolonomy first second) :
    first.capabilityView = second.capabilityView ∧
      first.acquisitionSignature ≠ second.acquisitionSignature :=
  ⟨holonomy.sameCurrentCapability, holonomy.genealogyDifferent⟩

end InterfacePurchaseHolonomy

/-- One explicit protected difference creates interface purchase holonomy. -/
theorem IP_T11C_interface_purchase_holonomy
    (first second : InterfacePurchaseReceipt family)
    (hCurrent : first.capabilityView = second.capabilityView)
    (hCost : first.selectedRoute.selection.selected.val.cost =
      second.selectedRoute.selection.selected.val.cost)
    (hHistory : first.acquisitionSignature ≠ second.acquisitionSignature) :
    InterfacePurchaseHolonomy first second :=
  ⟨hCurrent, hCost, hHistory⟩

/-- The complete IP-T11 synthesis. -/
theorem IP_T11_quote_selection_purchase_capitalization_and_holonomy
    (capitalization : InterfaceCapitalization purchase)
    (holonomy : InterfacePurchaseHolonomy first second) :
    capitalization.currentMarginalInterfacePrice = 0 ∧
    _root_.BeforeBirds.HistoricalReceipt.Occurs
      purchase.receipt.paper2Receipt
      (compiledInterfaceHistory purchase.receipt) ∧
    first.capabilityView = second.capabilityView ∧
    first.acquisitionSignature ≠ second.acquisitionSignature :=
  ⟨capitalization.zeroMarginal,
    capitalization.purchase_occurs_after_compilation,
    holonomy.sameCurrentCapability,
    holonomy.genealogyDifferent⟩

end InterfacePrice
