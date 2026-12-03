import InterfacePrice.CostProfile
import Mathlib.Logic.Equiv.Defs

/-!
# InterfacePrice.Calibration

Typed normal form for the price-calibration boundary.  The fields deliberately
have independent types; adapters between them must be declared separately.
-/

universe u₁ u₂ u₃ u₄ u₅ u₆ u₇

namespace InterfacePrice

/-- The seven principal lifecycle/calibration coordinates kept distinct in
Phase 1.  It is generic so later phases can substitute full receipt types. -/
structure PriceCalibrationNormalForm
    (StructuralQuote : Type u₁)
    (SelectedRoute : Type u₂)
    (HistoricalReceipt : Type u₃)
    (ProtocolPrice : Type u₄)
    (OraclePrice : Type u₅)
    (ProofPrice : Type u₆)
    (ShadowPrice : Type u₇) where
  structuralQuote : StructuralQuote
  selectedRoute : SelectedRoute
  historicalReceipt : HistoricalReceipt
  protocolPrice : ProtocolPrice
  oraclePrice : OraclePrice
  proofPrice : ProofPrice
  shadowPrice : ShadowPrice

/-- Explicit nested-product presentation of the normal form. -/
def priceCalibrationNormalFormEquiv
    {StructuralQuote : Type u₁} {SelectedRoute : Type u₂}
    {HistoricalReceipt : Type u₃} {ProtocolPrice : Type u₄}
    {OraclePrice : Type u₅} {ProofPrice : Type u₆}
    {ShadowPrice : Type u₇} :
    Equiv
      (PriceCalibrationNormalForm StructuralQuote SelectedRoute HistoricalReceipt
        ProtocolPrice OraclePrice ProofPrice ShadowPrice)
      (StructuralQuote × SelectedRoute × HistoricalReceipt × ProtocolPrice ×
        OraclePrice × ProofPrice × ShadowPrice) where
  toFun record :=
    (record.structuralQuote, record.selectedRoute, record.historicalReceipt,
      record.protocolPrice, record.oraclePrice, record.proofPrice,
      record.shadowPrice)
  invFun tuple :=
    { structuralQuote := tuple.1
      selectedRoute := tuple.2.1
      historicalReceipt := tuple.2.2.1
      protocolPrice := tuple.2.2.2.1
      oraclePrice := tuple.2.2.2.2.1
      proofPrice := tuple.2.2.2.2.2.1
      shadowPrice := tuple.2.2.2.2.2.2 }
  left_inv record := by cases record; rfl
  right_inv tuple := by
    rcases tuple with ⟨s, r, h, c, o, p, d⟩
    rfl

/-- Exact determination through one visible projection. -/
def DeterminedBy {T A B : Type}
    (visible : T → A) (hidden : T → B) : Prop :=
  ∃ decode : A → B, ∀ item, hidden item = decode (visible item)

/-- A two-record collision refutes every decoder from the visible field. -/
theorem not_determinedBy_of_collision {T A B : Type}
    (visible : T → A) (hidden : T → B)
    (left right : T)
    (hVisible : visible left = visible right)
    (hHidden : hidden left ≠ hidden right) :
    ¬ DeterminedBy visible hidden := by
  rintro ⟨decode, hDecode⟩
  apply hHidden
  calc
    hidden left = decode (visible left) := hDecode left
    _ = decode (visible right) := by rw [hVisible]
    _ = hidden right := (hDecode right).symm

/-- Finite present-facing quote view used by Phase-1 non-inference controls. -/
structure StructuralQuoteView where
  goalId : String
  familyId : String
  minimalCandidateIds : List String
  costDigests : List String
  deriving Repr, DecidableEq

/-- Deferred calibration marker.  Paper 8 records the owner and type boundary
without developing oracle or proof strength internally. -/
structure DeferredCalibrationValue where
  calibration : PriceCalibrationTag
  descriptor : String
  sourceOwner : String
  deriving Repr, DecidableEq

/-- Concrete finite record used by the calibration controls. -/
abbrev Phase1CalibrationRecord :=
  PriceCalibrationNormalForm
    StructuralQuoteView
    (Option String)
    String
    Nat
    DeferredCalibrationValue
    DeferredCalibrationValue
    Nat

/-- IP-T0 normal-form half. -/
def IP_T0A_price_calibration_normal_form
    {StructuralQuote : Type u₁} {SelectedRoute : Type u₂}
    {HistoricalReceipt : Type u₃} {ProtocolPrice : Type u₄}
    {OraclePrice : Type u₅} {ProofPrice : Type u₆}
    {ShadowPrice : Type u₇} :
    Equiv
      (PriceCalibrationNormalForm StructuralQuote SelectedRoute HistoricalReceipt
        ProtocolPrice OraclePrice ProofPrice ShadowPrice)
      (StructuralQuote × SelectedRoute × HistoricalReceipt × ProtocolPrice ×
        OraclePrice × ProofPrice × ShadowPrice) :=
  priceCalibrationNormalFormEquiv

/-- IP-T0 generic non-inference half. -/
theorem IP_T0B_calibration_non_inference_of_collision
    {T A B : Type}
    (visible : T → A) (hidden : T → B)
    (left right : T)
    (hVisible : visible left = visible right)
    (hHidden : hidden left ≠ hidden right) :
    ¬ DeterminedBy visible hidden :=
  not_determinedBy_of_collision visible hidden left right hVisible hHidden

/-- Structural quote, historical receipt, protocol, oracle, proof, and shadow
coordinates are stored as separate typed data. -/
theorem IP_T0_price_calibration_separation_and_non_inference_normal_form :
    PriceCalibrationTag.structuralInterfaceQuote ≠
      PriceCalibrationTag.historicalPurchasePrice ∧
    PriceCalibrationTag.protocolPresentationPrice ≠
      PriceCalibrationTag.oraclePrice ∧
    PriceCalibrationTag.oraclePrice ≠ PriceCalibrationTag.proofPrice ∧
    PriceCalibrationTag.interfaceShadowPrice ≠
      PriceCalibrationTag.structuralInterfaceQuote := by
  decide

end InterfacePrice
