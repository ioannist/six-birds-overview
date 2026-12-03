import BeforeBirds.Freeness
import BeforeBirds.HistoricalReceipt

/-!
# Purchase compilation and capitalization

A compilation does not erase the purchase that made a capacity available.  It
installs the capacity as an ordinary internal primitive of a later package,
records a compiled event by append-only extension, and carries the original
source, payment, residual, audit, and nonclaim data forward.

The development is deliberately finite and exact.  It formalizes the
project-level abstraction of Foundations V's E4 repair-compilation pattern and
E14 provenance-laundering boundary; it does not claim that those domain laws
prove the generic theorem automatically.
-/
namespace BeforeBirds

/-- A capacity is compiled as a primitive when it is installed in the seed of
its current package.  This is stronger than bare closure membership and gives a
zero-extension internal derivation immediately. -/
structure CompiledPrimitive (T : TheoryPackage α) (x : α) : Prop where
  installedAsSeed : T.seed x

namespace CompiledPrimitive

/-- Every compiled primitive is free in the current package. -/
theorem free
    {T : TheoryPackage α} {x : α}
    (compiled : CompiledPrimitive T x) : Free T x :=
  seed_free T compiled.installedAsSeed

/-- A compiled primitive is internally derivable without a package extension. -/
theorem internalDerivable
    {T : TheoryPackage α} {x : α}
    (compiled : CompiledPrimitive T x) : InternalDerivable T x :=
  InternalDerivable.seed compiled.installedAsSeed

/-- A compiled primitive is zero-extension reachable. -/
theorem zeroExtensionReachable
    {T : TheoryPackage α} {x : α}
    (compiled : CompiledPrimitive T x) : ZeroExtensionReachable T x :=
  ⟨compiled.internalDerivable⟩

end CompiledPrimitive

/-- Zero marginal package-extension price means that the capacity is already
reachable internally from the current package.  Operational execution costs
may remain nonzero; this predicate concerns package change only. -/
def MarginalPriceZero (T : TheoryPackage α) (x : α) : Prop :=
  ZeroExtensionReachable T x

/-- A compiled primitive has zero marginal package-extension price. -/
theorem compiledPrimitive_marginalPriceZero
    {T : TheoryPackage α} {x : α}
    (compiled : CompiledPrimitive T x) : MarginalPriceZero T x :=
  compiled.zeroExtensionReachable

/-- Zero is componentwise minimal among all declared price profiles.  Thus a
zero-extension witness is a genuine minimal-price witness, not merely a cheap
candidate. -/
theorem zero_marginal_price_is_minimal
    {T : TheoryPackage α} {x : α}
    (_ : MarginalPriceZero T x) (candidate : PriceProfile) :
    PriceProfile.Dominates PriceProfile.zero candidate :=
  PriceProfile.zero_dominates candidate

/-- Current in-class behavior of a compiled capacity. -/
structure CompilationScope (UseCase : Type u) where
  inClass : UseCase → Prop
  succeeds : UseCase → Prop
  inClassSucceeds : ∀ useCase, inClass useCase → succeeds useCase

/-- A witnessed out-of-class failure.  The failure itself is not deleted when
in-class behavior becomes ordinary; it is paired with an explicit residual and
nonclaim. -/
structure OutOfClassBrittleness
    {UseCase : Type u} (scope : CompilationScope UseCase) where
  useCase : UseCase
  outsideClass : ¬ scope.inClass useCase
  failsOutside : ¬ scope.succeeds useCase
  residual : ResidualEntry
  residualWellFormed : ResidualEntry.WellFormed residual
  nonclaim : NonclaimEntry
  nonclaimWellFormed : NonclaimEntry.WellFormed nonclaim

/-- A proof-bearing capitalization record.  It links one verified purchase to a
later package that installs the purchased item as an internal primitive.  The
post-compilation receipt and history are derived below rather than supplied as
unrelated fields. -/
structure PurchaseCompilation
    (source purchased compiled : TheoryPackage Item) (x : Item)
    (Lost Added Freed Residual UseCase : Type) where
  purchaseRecord :
    VerifiedPurchaseReceipt source purchased x Lost Added Freed Residual
  compilationExtension : PackageExtension purchased compiled
  compiledPrimitive : CompiledPrimitive compiled x
  historyBefore : HistoricalReceipt Item Lost Added Freed Residual
  purchaseOccursBefore :
    HistoricalReceipt.Occurs purchaseRecord.receipt historyBefore
  scope : CompilationScope UseCase
  brittleness : List (OutOfClassBrittleness scope)

namespace PurchaseCompilation

variable {Item : Type} {source purchased compiled : TheoryPackage Item} {x : Item}
  {Lost Added Freed Residual UseCase : Type}

/-- Residual entries introduced specifically by the declared out-of-class
brittleness witnesses. -/
def brittlenessResiduals
    (record : PurchaseCompilation source purchased compiled x
      Lost Added Freed Residual UseCase) : List ResidualEntry :=
  record.brittleness.map fun witness => witness.residual

/-- Nonclaims introduced specifically by the declared out-of-class brittleness
witnesses. -/
def brittlenessNonclaims
    (record : PurchaseCompilation source purchased compiled x
      Lost Added Freed Residual UseCase) : List NonclaimEntry :=
  record.brittleness.map fun witness => witness.nonclaim

/-- The compiled event keeps every old receipt field, changes the current
receipt disposition to `compiled`, and appends newly exposed brittleness
residuals and nonclaims. -/
def compiledReceipt
    (record : PurchaseCompilation source purchased compiled x
      Lost Added Freed Residual UseCase) :
    EnrichedReceipt Item Lost Added Freed Residual :=
  { record.purchaseRecord.receipt with
      disposition := .compiled
      historicalResiduals :=
        record.purchaseRecord.receipt.historicalResiduals ++
          record.brittlenessResiduals
      nonclaims :=
        record.purchaseRecord.receipt.nonclaims ++
          record.brittlenessNonclaims }

/-- Compilation extends history by appending the compiled event. -/
def postHistory
    (record : PurchaseCompilation source purchased compiled x
      Lost Added Freed Residual UseCase) :
    HistoricalReceipt Item Lost Added Freed Residual :=
  HistoricalReceipt.appendStep record.historyBefore record.compiledReceipt

@[simp] theorem compiledReceipt_item
    (record : PurchaseCompilation source purchased compiled x
      Lost Added Freed Residual UseCase) :
    record.compiledReceipt.item = record.purchaseRecord.receipt.item :=
  rfl

@[simp] theorem compiledReceipt_local
    (record : PurchaseCompilation source purchased compiled x
      Lost Added Freed Residual UseCase) :
    record.compiledReceipt.local = record.purchaseRecord.receipt.local :=
  rfl

@[simp] theorem compiledReceipt_sources
    (record : PurchaseCompilation source purchased compiled x
      Lost Added Freed Residual UseCase) :
    record.compiledReceipt.sources = record.purchaseRecord.receipt.sources :=
  rfl

@[simp] theorem compiledReceipt_price
    (record : PurchaseCompilation source purchased compiled x
      Lost Added Freed Residual UseCase) :
    record.compiledReceipt.price = record.purchaseRecord.receipt.price :=
  rfl

@[simp] theorem compiledReceipt_bridges
    (record : PurchaseCompilation source purchased compiled x
      Lost Added Freed Residual UseCase) :
    record.compiledReceipt.bridges = record.purchaseRecord.receipt.bridges :=
  rfl

@[simp] theorem compiledReceipt_audits
    (record : PurchaseCompilation source purchased compiled x
      Lost Added Freed Residual UseCase) :
    record.compiledReceipt.audits = record.purchaseRecord.receipt.audits :=
  rfl

@[simp] theorem compiledReceipt_timing
    (record : PurchaseCompilation source purchased compiled x
      Lost Added Freed Residual UseCase) :
    record.compiledReceipt.timing = record.purchaseRecord.receipt.timing :=
  rfl

@[simp] theorem compiledReceipt_attribution
    (record : PurchaseCompilation source purchased compiled x
      Lost Added Freed Residual UseCase) :
    record.compiledReceipt.attribution =
      record.purchaseRecord.receipt.attribution :=
  rfl

@[simp] theorem compiledReceipt_disposition
    (record : PurchaseCompilation source purchased compiled x
      Lost Added Freed Residual UseCase) :
    record.compiledReceipt.disposition = .compiled :=
  rfl

@[simp] theorem compiledReceipt_residuals
    (record : PurchaseCompilation source purchased compiled x
      Lost Added Freed Residual UseCase) :
    record.compiledReceipt.historicalResiduals =
      record.purchaseRecord.receipt.historicalResiduals ++
        record.brittlenessResiduals :=
  rfl

@[simp] theorem compiledReceipt_nonclaims
    (record : PurchaseCompilation source purchased compiled x
      Lost Added Freed Residual UseCase) :
    record.compiledReceipt.nonclaims =
      record.purchaseRecord.receipt.nonclaims ++
        record.brittlenessNonclaims :=
  rfl

/-- The current package supplies the item as free content. -/
theorem item_free_after_compilation
    (record : PurchaseCompilation source purchased compiled x
      Lost Added Freed Residual UseCase) :
    Free compiled x :=
  record.compiledPrimitive.free

/-- Ordinary use of the compiled item needs no new package extension. -/
theorem item_zero_extension_reachable
    (record : PurchaseCompilation source purchased compiled x
      Lost Added Freed Residual UseCase) :
    ZeroExtensionReachable compiled x :=
  record.compiledPrimitive.zeroExtensionReachable

/-- The marginal package-extension price is zero after compilation. -/
theorem marginal_price_zero_after_compilation
    (record : PurchaseCompilation source purchased compiled x
      Lost Added Freed Residual UseCase) :
    MarginalPriceZero compiled x :=
  compiledPrimitive_marginalPriceZero record.compiledPrimitive

/-- Every declared in-class use succeeds. -/
theorem in_class_use_succeeds
    (record : PurchaseCompilation source purchased compiled x
      Lost Added Freed Residual UseCase)
    (useCase : UseCase) (hInClass : record.scope.inClass useCase) :
    record.scope.succeeds useCase :=
  record.scope.inClassSucceeds useCase hInClass

/-- The post-compilation history is an append-only extension. -/
theorem history_extends
    (record : PurchaseCompilation source purchased compiled x
      Lost Added Freed Residual UseCase) :
    HistoricalReceipt.Extends record.historyBefore record.postHistory :=
  HistoricalReceipt.extends_appendStep record.historyBefore record.compiledReceipt

/-- The accepted purchase occurrence remains after compilation. -/
theorem purchase_occurs_after_compilation
    (record : PurchaseCompilation source purchased compiled x
      Lost Added Freed Residual UseCase) :
    HistoricalReceipt.Occurs record.purchaseRecord.receipt record.postHistory :=
  HistoricalReceipt.appendStep_preserves_old
    record.historyBefore record.compiledReceipt record.purchaseRecord.receipt
    record.purchaseOccursBefore

/-- The new compiled event is also present. -/
theorem compiled_event_occurs
    (record : PurchaseCompilation source purchased compiled x
      Lost Added Freed Residual UseCase) :
    HistoricalReceipt.Occurs record.compiledReceipt record.postHistory :=
  HistoricalReceipt.appendStep_contains_new record.historyBefore record.compiledReceipt

/-- The original named source remains in the compiled event. -/
theorem source_entry_preserved
    (record : PurchaseCompilation source purchased compiled x
      Lost Added Freed Residual UseCase) :
    record.purchaseRecord.purchase.gate.sourceEntry ∈
      record.compiledReceipt.sources := by
  simpa using record.purchaseRecord.sourceRecorded

/-- Compilation preserves the payment price and retains the proof that the
original payment route was licensed. -/
theorem payment_history_preserved
    (record : PurchaseCompilation source purchased compiled x
      Lost Added Freed Residual UseCase) :
    PaymentEntry.Valid record.purchaseRecord.purchase.gate.paymentEntry ∧
    record.compiledReceipt.price =
      record.purchaseRecord.purchase.gate.paymentEntry.price :=
  ⟨record.purchaseRecord.purchase.gate.paymentWitness.valid,
    record.purchaseRecord.priceMatches⟩

/-- Every old residual remains present in the compiled event. -/
theorem prior_residual_preserved
    (record : PurchaseCompilation source purchased compiled x
      Lost Added Freed Residual UseCase)
    {residual : ResidualEntry}
    (hResidual : residual ∈ record.purchaseRecord.receipt.historicalResiduals) :
    residual ∈ record.compiledReceipt.historicalResiduals := by
  exact List.mem_append_left record.brittlenessResiduals hResidual

/-- Every old nonclaim remains present in the compiled event. -/
theorem prior_nonclaim_preserved
    (record : PurchaseCompilation source purchased compiled x
      Lost Added Freed Residual UseCase)
    {nonclaim : NonclaimEntry}
    (hNonclaim : nonclaim ∈ record.purchaseRecord.receipt.nonclaims) :
    nonclaim ∈ record.compiledReceipt.nonclaims := by
  exact List.mem_append_left record.brittlenessNonclaims hNonclaim

/-- Every declared out-of-class failure contributes its residual to the
compiled event. -/
theorem brittleness_residual_recorded
    (record : PurchaseCompilation source purchased compiled x
      Lost Added Freed Residual UseCase)
    {witness : OutOfClassBrittleness record.scope}
    (hWitness : witness ∈ record.brittleness) :
    witness.residual ∈ record.compiledReceipt.historicalResiduals := by
  apply List.mem_append_right
  exact List.mem_map_of_mem (f := fun entry => entry.residual) hWitness

/-- Every declared out-of-class failure contributes its nonclaim to the
compiled event. -/
theorem brittleness_nonclaim_recorded
    (record : PurchaseCompilation source purchased compiled x
      Lost Added Freed Residual UseCase)
    {witness : OutOfClassBrittleness record.scope}
    (hWitness : witness ∈ record.brittleness) :
    witness.nonclaim ∈ record.compiledReceipt.nonclaims := by
  apply List.mem_append_right
  exact List.mem_map_of_mem (f := fun entry => entry.nonclaim) hWitness

/-- If the purchase source was external, the compiled event still contains
that same external source entry.  Becoming a current primitive does not rewrite
its historical source kind to `native`. -/
theorem external_source_remains_external
    (record : PurchaseCompilation source purchased compiled x
      Lost Added Freed Residual UseCase)
    (hExternal :
      record.purchaseRecord.purchase.gate.sourceEntry.sourceKind =
        .external) :
    ∃ sourceEntry,
      sourceEntry ∈ record.compiledReceipt.sources ∧
      sourceEntry.sourceKind = .external :=
  ⟨record.purchaseRecord.purchase.gate.sourceEntry,
    record.source_entry_preserved, hExternal⟩

/-- A paid purchase has nonzero historical price even after its capacity has
zero marginal package-extension price in the compiled package. -/
theorem historical_price_positive_of_paid
    (record : PurchaseCompilation source purchased compiled x
      Lost Added Freed Residual UseCase)
    (hPaid : record.purchaseRecord.purchase.gate.paymentEntry.mode = .paid) :
    PriceProfile.IsPositive record.compiledReceipt.price := by
  have hValid :
      PaymentEntry.Valid record.purchaseRecord.purchase.gate.paymentEntry :=
    record.purchaseRecord.purchase.gate.paymentWitness.valid
  unfold PaymentEntry.Valid at hValid
  rw [hPaid] at hValid
  show record.compiledReceipt.price ≠ PriceProfile.zero
  rw [compiledReceipt_price, record.purchaseRecord.priceMatches]
  exact hValid.1

/-- Current-use projection used by the silent-rewrite toy.  It deliberately
forgets genealogy and therefore cannot certify lawful compilation. -/
structure CurrentCompilationView
    (Item Lost Added Freed Residual : Type) where
  item : Item
  «local» : LocalReceipt Lost Added Freed Residual
  disposition : CurrentDisposition

/-- Forget source, price, residual, and nonclaim history. -/
def currentView
    (receipt : EnrichedReceipt Item Lost Added Freed Residual) :
    CurrentCompilationView Item Lost Added Freed Residual where
  item := receipt.item
  «local» := receipt.local
  disposition := receipt.disposition

/-- Candidate compiled receipt preserves the purchase provenance needed by the
project-level capitalization theorem. -/
def PreservesPurchaseProvenance
    (record : PurchaseCompilation source purchased compiled x
      Lost Added Freed Residual UseCase)
    (candidate : EnrichedReceipt Item Lost Added Freed Residual) : Prop :=
  record.purchaseRecord.purchase.gate.sourceEntry ∈ candidate.sources ∧
  candidate.price = record.purchaseRecord.purchase.gate.paymentEntry.price ∧
  record.purchaseRecord.purchase.gate.bridgeEntry ∈ candidate.bridges ∧
  record.purchaseRecord.purchase.gate.auditEntry ∈ candidate.audits

/-- The derived compiled event preserves the proof-bearing purchase provenance. -/
theorem compiledReceipt_preserves_purchase_provenance
    (record : PurchaseCompilation source purchased compiled x
      Lost Added Freed Residual UseCase) :
    PreservesPurchaseProvenance record record.compiledReceipt :=
  ⟨record.source_entry_preserved,
    record.payment_history_preserved.2,
    by simpa using record.purchaseRecord.bridgeRecorded,
    by simpa using record.purchaseRecord.auditRecorded⟩

/-- Complete theorem conclusion for BBR-T3. -/
structure CapitalizationConclusion
    (record : PurchaseCompilation source purchased compiled x
      Lost Added Freed Residual UseCase) : Prop where
  freeNow : Free compiled x
  zeroExtensionNow : ZeroExtensionReachable compiled x
  zeroMarginalPrice : MarginalPriceZero compiled x
  oldPurchasePersists :
    HistoricalReceipt.Occurs record.purchaseRecord.receipt record.postHistory
  compiledEventRecorded :
    HistoricalReceipt.Occurs record.compiledReceipt record.postHistory
  sourcePreserved :
    record.purchaseRecord.purchase.gate.sourceEntry ∈ record.compiledReceipt.sources
  paymentPreserved :
    PaymentEntry.Valid record.purchaseRecord.purchase.gate.paymentEntry ∧
    record.compiledReceipt.price =
      record.purchaseRecord.purchase.gate.paymentEntry.price
  oldResidualsPreserved :
    ∀ residual,
      residual ∈ record.purchaseRecord.receipt.historicalResiduals →
        residual ∈ record.compiledReceipt.historicalResiduals
  oldNonclaimsPreserved :
    ∀ nonclaim,
      nonclaim ∈ record.purchaseRecord.receipt.nonclaims →
        nonclaim ∈ record.compiledReceipt.nonclaims
  inClassSuccess :
    ∀ useCase, record.scope.inClass useCase → record.scope.succeeds useCase
  brittlenessRecorded :
    ∀ witness, witness ∈ record.brittleness →
      witness.residual ∈ record.compiledReceipt.historicalResiduals ∧
      witness.nonclaim ∈ record.compiledReceipt.nonclaims

/-- BBR-T3 — Purchase Compilation / Capitalization.

A proof-bearing historical purchase may become an ordinary internal primitive
of a later package.  Its marginal package-extension price is then zero, while
the accepted purchase occurrence, source, payment, old residuals, old
nonclaims, and newly declared out-of-class brittleness all remain carried. -/
theorem BBR_T3_purchase_compilation_capitalization
    (record : PurchaseCompilation source purchased compiled x
      Lost Added Freed Residual UseCase) :
    CapitalizationConclusion record := by
  refine {
    freeNow := record.item_free_after_compilation
    zeroExtensionNow := record.item_zero_extension_reachable
    zeroMarginalPrice := record.marginal_price_zero_after_compilation
    oldPurchasePersists := record.purchase_occurs_after_compilation
    compiledEventRecorded := record.compiled_event_occurs
    sourcePreserved := record.source_entry_preserved
    paymentPreserved := record.payment_history_preserved
    oldResidualsPreserved := ?_
    oldNonclaimsPreserved := ?_
    inClassSuccess := ?_
    brittlenessRecorded := ?_ }
  · intro residual hResidual
    exact record.prior_residual_preserved hResidual
  · intro nonclaim hNonclaim
    exact record.prior_nonclaim_preserved hNonclaim
  · intro useCase hInClass
    exact record.in_class_use_succeeds useCase hInClass
  · intro witness hWitness
    exact ⟨record.brittleness_residual_recorded hWitness,
      record.brittleness_nonclaim_recorded hWitness⟩

end PurchaseCompilation
end BeforeBirds
