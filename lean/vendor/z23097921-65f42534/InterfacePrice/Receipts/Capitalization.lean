import InterfacePrice.Receipts
import BeforeBirds.Compilation

/-! # Interface purchase capitalization -/

universe u

namespace InterfacePrice

/-- The compiled event preserves every Paper-2 receipt field except the current
disposition, which becomes `compiled`. -/
def compiledInterfacePaper2Receipt
    (purchase : InterfacePurchaseReceipt family) : Paper2InterfaceReceipt :=
  purchase.paper2Receipt.withDisposition .compiled

/-- Append-only history after compilation. -/
def compiledInterfaceHistory
    (purchase : InterfacePurchaseReceipt family) : Paper2InterfaceHistory :=
  _root_.BeforeBirds.HistoricalReceipt.appendStep
    purchase.paper2History (compiledInterfacePaper2Receipt purchase)

/-- Current compiled capability with zero marginal package-extension price. -/
structure InterfaceCapitalization
    (purchase : VerifiedInterfacePurchaseReceipt family) where
  compiledCapabilityId : String
  compiledEventId : String
  currentMarginalInterfacePrice : Nat
  zeroMarginal : currentMarginalInterfacePrice = 0
  compiledEventNamed : compiledEventId ≠ ""

namespace InterfaceCapitalization

/-- The accepted purchase occurrence persists after the compiled event is
appended. -/
theorem purchase_occurs_after_compilation
    (record : InterfaceCapitalization purchase) :
    _root_.BeforeBirds.HistoricalReceipt.Occurs
      purchase.receipt.paper2Receipt
      (compiledInterfaceHistory purchase.receipt) :=
  _root_.BeforeBirds.HistoricalReceipt.appendStep_preserves_old
    purchase.receipt.paper2History
    (compiledInterfacePaper2Receipt purchase.receipt)
    purchase.receipt.paper2Receipt
    purchase.receipt.purchaseOccurs

/-- The new compiled occurrence is also recorded. -/
theorem compiled_event_occurs
    (record : InterfaceCapitalization purchase) :
    _root_.BeforeBirds.HistoricalReceipt.Occurs
      (compiledInterfacePaper2Receipt purchase.receipt)
      (compiledInterfaceHistory purchase.receipt) :=
  _root_.BeforeBirds.HistoricalReceipt.appendStep_contains_new
    purchase.receipt.paper2History
    (compiledInterfacePaper2Receipt purchase.receipt)

/-- Compilation does not rewrite the historical Paper-2 price. -/
theorem historical_price_preserved
    (record : InterfaceCapitalization purchase) :
    (compiledInterfacePaper2Receipt purchase.receipt).price =
      purchase.receipt.bookedPrice := by
  calc
    (compiledInterfacePaper2Receipt purchase.receipt).price =
        purchase.receipt.paper2Receipt.price := rfl
    _ = purchase.receipt.bookedPrice := purchase.receipt.paper2PriceMatches

end InterfaceCapitalization

/-- IP-T11B — current marginal price may become zero while the paid purchase
and its historical interface cost remain present. -/
theorem IP_T11B_interface_purchase_capitalization
    (record : InterfaceCapitalization purchase) :
    record.currentMarginalInterfacePrice = 0 ∧
    _root_.BeforeBirds.HistoricalReceipt.Occurs
      purchase.receipt.paper2Receipt
      (compiledInterfaceHistory purchase.receipt) ∧
    (compiledInterfacePaper2Receipt purchase.receipt).price =
      purchase.receipt.bookedPrice :=
  ⟨record.zeroMarginal,
    record.purchase_occurs_after_compilation,
    record.historical_price_preserved⟩

/-- State of a purchased interface under the same-capability reuse policy.
Compilation installs the capability; acquisition remains a historical event. -/
structure PurchasedInterfaceState (family : CandidateFamilyContract Package) where
  purchase : VerifiedInterfacePurchaseReceipt family
  installed : Bool
  history : Paper2InterfaceHistory

/-- Before installation, the marginal interface charge is the purchase's
declared marginal charge. Reusing an installed capability costs zero. -/
def sameCapabilityReuseMarginal (s : PurchasedInterfaceState family) : Nat :=
  if s.installed then 0 else s.purchase.receipt.currentMarginalInterfacePrice

/-- Compile a verified purchase by appending its compiled event and installing
the capability. -/
def compileVerifiedInterfacePurchase
    (purchase : VerifiedInterfacePurchaseReceipt family) :
    PurchasedInterfaceState family :=
  { purchase := purchase
    installed := true
    history := compiledInterfaceHistory purchase.receipt }

/-- Capitalization follows from the compiler operation and the explicit
same-capability reuse policy; no zero-price field is supplied. -/
theorem compiled_purchase_zero_reuse_marginal_and_preserves_receipt
    (purchase : VerifiedInterfacePurchaseReceipt family) :
    sameCapabilityReuseMarginal (compileVerifiedInterfacePurchase purchase) = 0 ∧
    _root_.BeforeBirds.HistoricalReceipt.Occurs
      purchase.receipt.paper2Receipt
      (compileVerifiedInterfacePurchase purchase).history ∧
    (compiledInterfacePaper2Receipt purchase.receipt).price =
      purchase.receipt.bookedPrice := by
  refine ⟨rfl, ?_, purchase.receipt.paper2PriceMatches⟩
  exact _root_.BeforeBirds.HistoricalReceipt.appendStep_preserves_old
    purchase.receipt.paper2History
    (compiledInterfacePaper2Receipt purchase.receipt)
    purchase.receipt.paper2Receipt
    purchase.receipt.purchaseOccurs

/-- A per-use fee policy need not capitalize to zero. -/
def perUseFeeMarginal (fee : Nat) (_s : PurchasedInterfaceState family) : Nat := fee

theorem compiled_purchase_per_use_fee_counterexample
    (purchase : VerifiedInterfacePurchaseReceipt family) :
    perUseFeeMarginal 1 (compileVerifiedInterfacePurchase purchase) ≠ 0 := by
  simp [perUseFeeMarginal]

end InterfacePrice
