import InterfacePrice.Receipts.Selection
import InterfacePrice.Calibration
import BeforeBirds.HistoricalReceipt
import AuditSurvival.Realizer.Receipt

/-!
# Interface purchase receipts

A structural quote becomes a historical purchase only after a quote member is
selected and source, valuation, Paper-2, and Paper-7 realization data are
supplied.
-/

universe u

namespace InterfacePrice

/-- A declared booking rule from eight structural burdens to Paper 2's
nine-coordinate historical purchase profile.  No canonical rule is built in. -/
structure AcquisitionValuation where
  valuationId : String
  book : InterfaceCostProfile → _root_.BeforeBirds.PriceProfile
  bookingRule : String
  sourceReceiptId : String

/-- Paper-2 receipt type used by the finite interface adapter. -/
abbrev Paper2InterfaceReceipt :=
  _root_.BeforeBirds.EnrichedReceipt String String String String String

/-- Paper-2 append-only history type used by the finite interface adapter. -/
abbrev Paper2InterfaceHistory :=
  _root_.BeforeBirds.HistoricalReceipt String String String String String

/-- Selected quote plus actual historical and realization data. -/
structure InterfacePurchaseReceipt
    (family : CandidateFamilyContract Package) where
  currentCapabilityId : String
  selectedRoute : SelectedStructuralRoute family
  acquisitionValuation : AcquisitionValuation
  bookedPrice : _root_.BeforeBirds.PriceProfile
  bookingMatches :
    bookedPrice = acquisitionValuation.book selectedRoute.selection.selected.val.cost
  paper2Receipt : Paper2InterfaceReceipt
  paper2PriceMatches : paper2Receipt.price = bookedPrice
  paper2History : Paper2InterfaceHistory
  purchaseOccurs :
    _root_.BeforeBirds.HistoricalReceipt.Occurs paper2Receipt paper2History
  realizerReceipt : _root_.AuditSurvival.Realizer.VerifiedRealizerReceipt
  purchaseEventId : String
  futurePermissions : List String
  currentMarginalInterfacePrice : Nat

namespace InterfacePurchaseReceipt

/-- Minimal internal coherence of the joint receipt. -/
def WellFormed
    (receipt : InterfacePurchaseReceipt family) : Prop :=
  receipt.currentCapabilityId ≠ "" ∧
  receipt.selectedRoute.routeId ≠ "" ∧
  receipt.selectedRoute.selection.selectionPolicyId ≠ "" ∧
  receipt.acquisitionValuation.valuationId ≠ "" ∧
  receipt.acquisitionValuation.bookingRule ≠ "" ∧
  receipt.acquisitionValuation.sourceReceiptId ≠ "" ∧
  receipt.paper2Receipt.price = receipt.bookedPrice ∧
  receipt.realizerReceipt.receipt.WellFormed ∧
  receipt.purchaseEventId ≠ ""

/-- The historical interface coordinate is one coordinate of a larger
Paper-2 price profile. -/
def historicalInterfaceCost
    (receipt : InterfacePurchaseReceipt family) : Nat :=
  receipt.bookedPrice.interfaceCost

/-- Current capability projection, deliberately forgetting acquisition
history. -/
def currentView
    (receipt : InterfacePurchaseReceipt family) : String × String :=
  (receipt.currentCapabilityId,
    receipt.selectedRoute.selection.selected.val.candidateId)

end InterfacePurchaseReceipt

/-- Proof-bearing admission of one complete interface purchase receipt. -/
structure VerifiedInterfacePurchaseReceipt
    (family : CandidateFamilyContract Package) where
  receipt : InterfacePurchaseReceipt family
  wellFormed : receipt.WellFormed

/-- Constructor theorem: quote selection alone is insufficient, but selection
plus explicit acquisition, Paper-2, and Paper-7 realization data constructs a
complete interface purchase receipt. -/
theorem IP_T11A_selected_quote_plus_acquisition_constructs_purchase
    (selectedRoute : SelectedStructuralRoute family)
    (valuation : AcquisitionValuation)
    (bookedPrice : _root_.BeforeBirds.PriceProfile)
    (hBooked :
      bookedPrice = valuation.book selectedRoute.selection.selected.val.cost)
    (paper2Receipt : Paper2InterfaceReceipt)
    (hPaper2Price : paper2Receipt.price = bookedPrice)
    (paper2History : Paper2InterfaceHistory)
    (hOccurs :
      _root_.BeforeBirds.HistoricalReceipt.Occurs paper2Receipt paper2History)
    (realizerReceipt : _root_.AuditSurvival.Realizer.VerifiedRealizerReceipt)
    (capabilityId purchaseEventId : String)
    (futurePermissions : List String)
    (currentMarginalInterfacePrice : Nat)
    (hCapability : capabilityId ≠ "")
    (hRoute : selectedRoute.routeId ≠ "")
    (hSelection : selectedRoute.selection.selectionPolicyId ≠ "")
    (hValuation : valuation.valuationId ≠ "")
    (hRule : valuation.bookingRule ≠ "")
    (hValuationSource : valuation.sourceReceiptId ≠ "")
    (hEvent : purchaseEventId ≠ "") :
    Nonempty (VerifiedInterfacePurchaseReceipt family) := by
  let receipt : InterfacePurchaseReceipt family :=
    { currentCapabilityId := capabilityId
      selectedRoute := selectedRoute
      acquisitionValuation := valuation
      bookedPrice := bookedPrice
      bookingMatches := hBooked
      paper2Receipt := paper2Receipt
      paper2PriceMatches := hPaper2Price
      paper2History := paper2History
      purchaseOccurs := hOccurs
      realizerReceipt := realizerReceipt
      purchaseEventId := purchaseEventId
      futurePermissions := futurePermissions
      currentMarginalInterfacePrice := currentMarginalInterfacePrice }
  refine ⟨⟨receipt, ?_⟩⟩
  exact ⟨hCapability, hRoute, hSelection, hValuation, hRule,
    hValuationSource, hPaper2Price, realizerReceipt.wellFormed, hEvent⟩

/-- The interface-cost coordinate is only one projection of the Paper-2 price
vector.  Equal interface coordinates do not force equal profiles. -/
theorem interfaceCost_equal_does_not_force_price_equal_of_collision
    (left right : _root_.BeforeBirds.PriceProfile)
    (hInterface : left.interfaceCost = right.interfaceCost)
    (hPrice : left ≠ right) :
    ¬ DeterminedBy
        (fun price : _root_.BeforeBirds.PriceProfile => price.interfaceCost)
        (fun price : _root_.BeforeBirds.PriceProfile => price) :=
  not_determinedBy_of_collision
    (fun price : _root_.BeforeBirds.PriceProfile => price.interfaceCost)
    (fun price : _root_.BeforeBirds.PriceProfile => price)
    left right hInterface hPrice

end InterfacePrice
