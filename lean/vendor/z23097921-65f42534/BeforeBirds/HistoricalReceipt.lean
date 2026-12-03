import BeforeBirds.Extension
import BeforeBirds.LocalReceipt

/-!
# Enriched transition receipts and append-only finite histories

The Phase-1 product normal form is retained verbatim.  Phase 2 adds historical
occurrence, append-only status updates, and the persistence theorem.
-/
namespace BeforeBirds

structure EnrichedReceipt
    (Item Lost Added Freed Residual : Type) where
  item : Item
  «local» : LocalReceipt Lost Added Freed Residual
  sources : List SourceEntry
  price : PriceProfile
  bridges : List BridgeEntry
  audits : List AuditEntry
  timing : ReceiptTiming
  disposition : CurrentDisposition
  attribution : AttributionEntry
  historicalResiduals : List ResidualEntry
  nonclaims : List NonclaimEntry

/-- The enrichment payload contains exactly the fields that Paper 1's local
receipt does not carry.  Keeping this as a separate type makes the product
normal form of BBR-T1 explicit. -/
structure EnrichmentData (Item : Type) where
  item : Item
  sources : List SourceEntry
  price : PriceProfile
  bridges : List BridgeEntry
  audits : List AuditEntry
  timing : ReceiptTiming
  disposition : CurrentDisposition
  attribution : AttributionEntry
  historicalResiduals : List ResidualEntry
  nonclaims : List NonclaimEntry

namespace EnrichedReceipt

/-- Extract only the non-Paper-1 part of an enriched receipt. -/
def enrichment
    (r : EnrichedReceipt Item Lost Added Freed Residual) :
    EnrichmentData Item where
  item := r.item
  sources := r.sources
  price := r.price
  bridges := r.bridges
  audits := r.audits
  timing := r.timing
  disposition := r.disposition
  attribution := r.attribution
  historicalResiduals := r.historicalResiduals
  nonclaims := r.nonclaims

/-- Attach an independent enrichment payload to an unchanged Paper 1 receipt. -/
def attach
    («local» : LocalReceipt Lost Added Freed Residual)
    (data : EnrichmentData Item) :
    EnrichedReceipt Item Lost Added Freed Residual where
  item := data.item
  «local» := «local»
  sources := data.sources
  price := data.price
  bridges := data.bridges
  audits := data.audits
  timing := data.timing
  disposition := data.disposition
  attribution := data.attribution
  historicalResiduals := data.historicalResiduals
  nonclaims := data.nonclaims

@[simp] theorem attach_local
    («local» : LocalReceipt Lost Added Freed Residual)
    (data : EnrichmentData Item) :
    (attach «local» data).local = «local» :=
  rfl

@[simp] theorem enrichment_attach
    («local» : LocalReceipt Lost Added Freed Residual)
    (data : EnrichmentData Item) :
    enrichment (attach «local» data) = data := by
  cases data
  rfl

@[simp] theorem attach_enrichment
    (r : EnrichedReceipt Item Lost Added Freed Residual) :
    attach r.local (enrichment r) = r := by
  cases r
  rfl

/-- BBR-T1 product form: enrichment changes no Paper 1 coordinate, and every
receipt is uniquely reconstructed from its local receipt and enrichment data. -/
def productBijection :
    Bijection
      (EnrichedReceipt Item Lost Added Freed Residual)
      (LocalReceipt Lost Added Freed Residual × EnrichmentData Item) where
  toFun := fun r => (r.local, enrichment r)
  invFun := fun pair => attach pair.1 pair.2
  left_inv := by
    intro r
    exact attach_enrichment r
  right_inv := by
    intro pair
    cases pair with
    | mk «local» data =>
        simp

/-- A status change is represented by a new receipt entry, not by erasing or
mutating the historical entry. -/
def withDisposition
    (receipt : EnrichedReceipt Item Lost Added Freed Residual)
    (disposition : CurrentDisposition) :
    EnrichedReceipt Item Lost Added Freed Residual :=
  { receipt with disposition := disposition }

@[simp] theorem withDisposition_status
    (receipt : EnrichedReceipt Item Lost Added Freed Residual)
    (disposition : CurrentDisposition) :
    (withDisposition receipt disposition).disposition = disposition :=
  rfl

end EnrichedReceipt

/-- A verified purchase tied to the exact enriched receipt that records it.
The fields prevent the proof-bearing gate from drifting away from the local and
historical ledger entry. -/
structure VerifiedPurchaseReceipt
    (source target : TheoryPackage α) (x : α)
    (Lost Added Freed Residual : Type) where
  purchase : VerifiedPurchase source target x
  receipt : EnrichedReceipt α Lost Added Freed Residual
  itemMatches : receipt.item = x
  sourceRecorded : purchase.gate.sourceEntry ∈ receipt.sources
  priceMatches : receipt.price = purchase.gate.paymentEntry.price
  bridgeRecorded : purchase.gate.bridgeEntry ∈ receipt.bridges
  auditRecorded : purchase.gate.auditEntry ∈ receipt.audits
  timingMatches : receipt.timing = purchase.gate.timing
  attributionMatches : receipt.attribution = purchase.gate.attributionEntry
  residualsMatch : receipt.historicalResiduals = purchase.gate.residuals
  nonclaimsMatch : receipt.nonclaims = purchase.gate.nonclaims
  acceptedDisposition : receipt.disposition = .accepted

namespace VerifiedPurchaseReceipt

theorem carries_gate_receipts
    (record : VerifiedPurchaseReceipt source target x Lost Added Freed Residual) :
    record.purchase.gate.sourceEntry ∈ record.receipt.sources ∧
    record.receipt.price = record.purchase.gate.paymentEntry.price ∧
    record.purchase.gate.bridgeEntry ∈ record.receipt.bridges ∧
    record.purchase.gate.auditEntry ∈ record.receipt.audits :=
  ⟨record.sourceRecorded, record.priceMatches,
    record.bridgeRecorded, record.auditRecorded⟩

end VerifiedPurchaseReceipt

structure HistoricalReceipt
    (Item Lost Added Freed Residual : Type) where
  steps : List (EnrichedReceipt Item Lost Added Freed Residual)

namespace HistoricalReceipt

def appendStep
    (history : HistoricalReceipt Item Lost Added Freed Residual)
    (step : EnrichedReceipt Item Lost Added Freed Residual) :
    HistoricalReceipt Item Lost Added Freed Residual :=
  { steps := history.steps ++ [step] }

def Extends
    (old newer : HistoricalReceipt Item Lost Added Freed Residual) : Prop :=
  ∃ suffix, newer.steps = old.steps ++ suffix

def Occurs
    (step : EnrichedReceipt Item Lost Added Freed Residual)
    (history : HistoricalReceipt Item Lost Added Freed Residual) : Prop :=
  step ∈ history.steps

theorem extends_appendStep
    (history : HistoricalReceipt Item Lost Added Freed Residual)
    (step : EnrichedReceipt Item Lost Added Freed Residual) :
    Extends history (appendStep history step) := by
  exact ⟨[step], rfl⟩

theorem extends_refl
    (history : HistoricalReceipt Item Lost Added Freed Residual) :
    Extends history history := by
  exact ⟨[], by simp⟩

theorem extends_trans
    {first middle last : HistoricalReceipt Item Lost Added Freed Residual}
    (hFirstMiddle : Extends first middle)
    (hMiddleLast : Extends middle last) :
    Extends first last := by
  rcases hFirstMiddle with ⟨suffixOne, hOne⟩
  rcases hMiddleLast with ⟨suffixTwo, hTwo⟩
  refine ⟨suffixOne ++ suffixTwo, ?_⟩
  calc
    last.steps = middle.steps ++ suffixTwo := hTwo
    _ = (first.steps ++ suffixOne) ++ suffixTwo := by rw [hOne]
    _ = first.steps ++ (suffixOne ++ suffixTwo) := by simp [List.append_assoc]

theorem occurs_of_extends
    {old newer : HistoricalReceipt Item Lost Added Freed Residual}
    (hExtends : Extends old newer)
    {step : EnrichedReceipt Item Lost Added Freed Residual}
    (hOccurs : Occurs step old) :
    Occurs step newer := by
  rcases hExtends with ⟨suffix, hSuffix⟩
  unfold Occurs at hOccurs ⊢
  rw [hSuffix]
  exact List.mem_append_left suffix hOccurs

theorem appendStep_preserves_old
    (history : HistoricalReceipt Item Lost Added Freed Residual)
    (newStep oldStep : EnrichedReceipt Item Lost Added Freed Residual)
    (hOld : Occurs oldStep history) :
    Occurs oldStep (appendStep history newStep) :=
  occurs_of_extends (extends_appendStep history newStep) hOld

theorem appendStep_contains_new
    (history : HistoricalReceipt Item Lost Added Freed Residual)
    (step : EnrichedReceipt Item Lost Added Freed Residual) :
    Occurs step (appendStep history step) := by
  unfold Occurs appendStep
  simp

def appendStatusUpdate
    (history : HistoricalReceipt Item Lost Added Freed Residual)
    (receipt : EnrichedReceipt Item Lost Added Freed Residual)
    (newDisposition : CurrentDisposition) :
    HistoricalReceipt Item Lost Added Freed Residual :=
  appendStep history (receipt.withDisposition newDisposition)

theorem status_update_preserves_old
    (history : HistoricalReceipt Item Lost Added Freed Residual)
    (receipt : EnrichedReceipt Item Lost Added Freed Residual)
    (newDisposition : CurrentDisposition)
    (hOld : Occurs receipt history) :
    Occurs receipt (appendStatusUpdate history receipt newDisposition) :=
  appendStep_preserves_old history (receipt.withDisposition newDisposition) receipt hOld

theorem status_update_contains_new
    (history : HistoricalReceipt Item Lost Added Freed Residual)
    (receipt : EnrichedReceipt Item Lost Added Freed Residual)
    (newDisposition : CurrentDisposition) :
    Occurs (receipt.withDisposition newDisposition)
      (appendStatusUpdate history receipt newDisposition) :=
  appendStep_contains_new history (receipt.withDisposition newDisposition)

/-- BBR-T4 generic historical-persistence theorem. -/
theorem BBR_T4_historical_price_persistence
    {old newer : HistoricalReceipt Item Lost Added Freed Residual}
    (hExtends : Extends old newer)
    {step : EnrichedReceipt Item Lost Added Freed Residual}
    (hOccurs : Occurs step old) :
    Occurs step newer :=
  occurs_of_extends hExtends hOccurs

theorem failed_occurrence_persists
    {old newer : HistoricalReceipt Item Lost Added Freed Residual}
    (hExtends : Extends old newer)
    {step : EnrichedReceipt Item Lost Added Freed Residual}
    (hOccurs : Occurs step old)
    (_ : step.disposition = .failed) : Occurs step newer :=
  occurs_of_extends hExtends hOccurs

theorem revoked_occurrence_persists
    {old newer : HistoricalReceipt Item Lost Added Freed Residual}
    (hExtends : Extends old newer)
    {step : EnrichedReceipt Item Lost Added Freed Residual}
    (hOccurs : Occurs step old)
    (_ : step.disposition = .revoked) : Occurs step newer :=
  occurs_of_extends hExtends hOccurs

theorem refunded_occurrence_persists
    {old newer : HistoricalReceipt Item Lost Added Freed Residual}
    (hExtends : Extends old newer)
    {step : EnrichedReceipt Item Lost Added Freed Residual}
    (hOccurs : Occurs step old)
    (_ : step.disposition = .refunded) : Occurs step newer :=
  occurs_of_extends hExtends hOccurs

theorem withdrawn_occurrence_persists
    {old newer : HistoricalReceipt Item Lost Added Freed Residual}
    (hExtends : Extends old newer)
    {step : EnrichedReceipt Item Lost Added Freed Residual}
    (hOccurs : Occurs step old)
    (_ : step.disposition = .withdrawn) : Occurs step newer :=
  occurs_of_extends hExtends hOccurs

theorem discharged_occurrence_persists
    {old newer : HistoricalReceipt Item Lost Added Freed Residual}
    (hExtends : Extends old newer)
    {step : EnrichedReceipt Item Lost Added Freed Residual}
    (hOccurs : Occurs step old)
    (_ : step.disposition = .discharged) : Occurs step newer :=
  occurs_of_extends hExtends hOccurs

theorem compiled_occurrence_persists
    {old newer : HistoricalReceipt Item Lost Added Freed Residual}
    (hExtends : Extends old newer)
    {step : EnrichedReceipt Item Lost Added Freed Residual}
    (hOccurs : Occurs step old)
    (_ : step.disposition = .compiled) : Occurs step newer :=
  occurs_of_extends hExtends hOccurs

end HistoricalReceipt

namespace HistoricalPrice

/-- Any scalar computed only from a Paper-1 local receipt takes the same value
on two enriched receipts with the same local projection. -/
theorem same_local_same_scalar
    (first second : EnrichedReceipt Item Lost Added Freed Residual)
    (scalar : LocalReceipt Lost Added Freed Residual → Nat)
    (hLocal : first.local = second.local) :
    scalar first.local = scalar second.local := by
  exact congrArg scalar hLocal

/-- If two enriched receipts have the same local projection but distinct
historical prices, no deterministic decoder of any local-only scalar can
reconstruct both prices. -/
theorem no_local_scalar_decoder_of_price_collision
    (first second : EnrichedReceipt Item Lost Added Freed Residual)
    (scalar : LocalReceipt Lost Added Freed Residual → Nat)
    (decoder : Nat → PriceProfile)
    (hLocal : first.local = second.local)
    (hPrice : first.price ≠ second.price) :
    ¬ (decoder (scalar first.local) = first.price ∧
       decoder (scalar second.local) = second.price) := by
  intro hRecovers
  have hScalar : scalar first.local = scalar second.local :=
    same_local_same_scalar first second scalar hLocal
  have hPricesEqual : first.price = second.price := by
    calc
      first.price = decoder (scalar first.local) := hRecovers.1.symm
      _ = decoder (scalar second.local) := congrArg decoder hScalar
      _ = second.price := hRecovers.2
  exact hPrice hPricesEqual

/-- BBR-T6: historical price is not reconstructible from any scalar whose
only input is the Paper-1 local receipt, whenever a same-local/different-price
collision is exhibited. -/
theorem BBR_T6_no_scalar_exchange_for_historical_price
    (first second : EnrichedReceipt Item Lost Added Freed Residual)
    (scalar : LocalReceipt Lost Added Freed Residual → Nat)
    (decoder : Nat → PriceProfile)
    (hLocal : first.local = second.local)
    (hPrice : first.price ≠ second.price) :
    ¬ (decoder (scalar first.local) = first.price ∧
       decoder (scalar second.local) = second.price) :=
  no_local_scalar_decoder_of_price_collision
    first second scalar decoder hLocal hPrice

end HistoricalPrice
end BeforeBirds
