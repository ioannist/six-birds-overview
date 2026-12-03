import BeforeBirds.Compilation
import BeforeBirds.Toys.PurchaseTrichotomy

/-!
# Phase-4 capitalization and silent-rewrite witnesses

BBR-M10 is a three-package chain.  An externally purchased item is free in the
purchased package but becomes a literal seed/internal primitive only in the
compiled package.  The accepted purchase and a compiled event coexist in the
append-only history.

BBR-M11 deletes the source and price while preserving the current item/local
view.  It therefore exhibits the provenance defect that BBR-T3 excludes.
-/
namespace BeforeBirds.Toys.Capitalization

open BeforeBirds
open BeforeBirds.Toys.PurchaseSupport
open BeforeBirds.Toys.PurchaseTrichotomy

/-- The compiled package installs both finite items directly in its seed. -/
def compiledSeed : Item → Prop
  | .base => True
  | .extra => True

/-- Identity closure is now sufficient because the purchased item has been
capitalized into the seed. -/
def compiledPackage : TheoryPackage Item where
  packageId := 202
  name := "phase4-compiled"
  seed := compiledSeed
  closure := identityClosure
  internalStep := fun _ _ => False

/-- Compilation preserves every free item of the purchased package. -/
def compilationExtension : PackageExtension targetPackage compiledPackage where
  extensionId := 201
  preservesFree := by
    intro x hx
    cases x <;> trivial

/-- The purchased item is now an internal primitive. -/
def compiledExtra : CompiledPrimitive compiledPackage .extra where
  installedAsSeed := by trivial

/-- Historical purchase ledger before compilation. -/
def historyBefore : HistoricalReceipt Item Nat Nat Nat Nat where
  steps := [semanticEnrichedReceipt]

theorem purchase_occurs_before :
    HistoricalReceipt.Occurs semanticEnrichedReceipt historyBefore := by
  simp [HistoricalReceipt.Occurs, historyBefore]

inductive UseCase where
  | declared
  | outside
  deriving Repr, DecidableEq, BEq

/-- The compiled primitive works on the declared class only. -/
def scope : CompilationScope UseCase where
  inClass := fun useCase => useCase = .declared
  succeeds := fun useCase => useCase = .declared
  inClassSucceeds := by
    intro useCase hInClass
    exact hInClass

/-- Out-of-class failure remains an explicit residual. -/
def brittlenessResidual : ResidualEntry where
  residualId := 410
  subject := "compiled primitive is not certified outside the declared class"
  disposition := .accepted

/-- The nonclaim prevents in-class success from being overread globally. -/
def brittlenessNonclaim : NonclaimEntry where
  nonclaimId := 410
  statement := "compilation does not certify out-of-class success"

/-- Exact brittleness witness for the outside use case. -/
def outsideBrittleness : OutOfClassBrittleness scope where
  useCase := .outside
  outsideClass := by
    show ¬ (UseCase.outside = UseCase.declared)
    decide
  failsOutside := by
    show ¬ (UseCase.outside = UseCase.declared)
    decide
  residual := brittlenessResidual
  residualWellFormed := by
    unfold ResidualEntry.WellFormed brittlenessResidual
    decide
  nonclaim := brittlenessNonclaim
  nonclaimWellFormed := by
    unfold NonclaimEntry.WellFormed brittlenessNonclaim
    decide

/-- BBR-M10 capitalization record. -/
def capitalization :
    PurchaseCompilation sourcePackage targetPackage compiledPackage .extra
      Nat Nat Nat Nat UseCase where
  purchaseRecord := semanticPurchaseReceipt
  compilationExtension := compilationExtension
  compiledPrimitive := compiledExtra
  historyBefore := historyBefore
  purchaseOccursBefore := purchase_occurs_before
  scope := scope
  brittleness := [outsideBrittleness]

/-- Current freeness and internal use after capitalization. -/
theorem extra_free_compiled : Free compiledPackage .extra :=
  capitalization.item_free_after_compilation

theorem extra_zero_extension_reachable :
    ZeroExtensionReachable compiledPackage .extra :=
  capitalization.item_zero_extension_reachable

theorem extra_zero_marginal_price :
    MarginalPriceZero compiledPackage .extra :=
  capitalization.marginal_price_zero_after_compilation

/-- The original paid price remains nonzero in the compiled receipt. -/
theorem historical_price_remains_positive :
    PriceProfile.IsPositive capitalization.compiledReceipt.price :=
  capitalization.historical_price_positive_of_paid rfl

/-- The external source is still present and still external. -/
theorem external_source_is_not_rewritten_native :
    ∃ entry,
      entry ∈ capitalization.compiledReceipt.sources ∧
      entry.sourceKind = .external :=
  capitalization.external_source_remains_external rfl

/-- The accepted purchase remains in the post-compilation history. -/
theorem accepted_purchase_persists :
    HistoricalReceipt.Occurs semanticEnrichedReceipt capitalization.postHistory :=
  capitalization.purchase_occurs_after_compilation

/-- The compiled event is appended rather than replacing the purchase. -/
theorem compiled_event_is_recorded :
    HistoricalReceipt.Occurs capitalization.compiledReceipt
      capitalization.postHistory :=
  capitalization.compiled_event_occurs

/-- The out-of-class residual and nonclaim are both present. -/
theorem brittleness_is_recorded :
    brittlenessResidual ∈ capitalization.compiledReceipt.historicalResiduals ∧
    brittlenessNonclaim ∈ capitalization.compiledReceipt.nonclaims := by
  have hWitness : outsideBrittleness ∈ capitalization.brittleness := by
    simp [capitalization]
  exact ⟨capitalization.brittleness_residual_recorded hWitness,
    capitalization.brittleness_nonclaim_recorded hWitness⟩

/-- Complete BBR-M10 witness. -/
theorem BBR_M10_capitalization_chain :
    ¬ Free sourcePackage .extra ∧
    Free targetPackage .extra ∧
    Free compiledPackage .extra ∧
    MarginalPriceZero compiledPackage .extra ∧
    PriceProfile.IsPositive capitalization.compiledReceipt.price ∧
    HistoricalReceipt.Occurs semanticEnrichedReceipt capitalization.postHistory ∧
    HistoricalReceipt.Occurs capitalization.compiledReceipt
      capitalization.postHistory :=
  ⟨extra_not_free_source, extra_free_target, extra_free_compiled,
    extra_zero_marginal_price, historical_price_remains_positive,
    accepted_purchase_persists, compiled_event_is_recorded⟩

/-- Refunding after compilation appends a new status event and preserves both
prior historical events. -/
def refundedHistory : HistoricalReceipt Item Nat Nat Nat Nat :=
  HistoricalReceipt.appendStatusUpdate capitalization.postHistory
    capitalization.compiledReceipt .refunded

theorem accepted_purchase_survives_refund :
    HistoricalReceipt.Occurs semanticEnrichedReceipt refundedHistory :=
  HistoricalReceipt.appendStep_preserves_old
    capitalization.postHistory (capitalization.compiledReceipt.withDisposition .refunded)
    semanticEnrichedReceipt accepted_purchase_persists

theorem compiled_event_survives_refund :
    HistoricalReceipt.Occurs capitalization.compiledReceipt refundedHistory :=
  HistoricalReceipt.status_update_preserves_old
    capitalization.postHistory capitalization.compiledReceipt .refunded
    compiled_event_is_recorded

/-- The rejected silent rewrite retains only the current item/local/status view
while deleting source and historical price. -/
def silentRewriteReceipt : EnrichedReceipt Item Nat Nat Nat Nat :=
  { capitalization.compiledReceipt with
      sources := []
      price := PriceProfile.zero }

/-- The current use-facing projection cannot see the deletion. -/
theorem silent_rewrite_same_current_view :
    PurchaseCompilation.currentView silentRewriteReceipt =
      PurchaseCompilation.currentView capitalization.compiledReceipt :=
  rfl

/-- But the source/payment provenance predicate detects the rewrite. -/
theorem silent_rewrite_has_provenance_defect :
    ¬ PurchaseCompilation.PreservesPurchaseProvenance
      capitalization silentRewriteReceipt := by
  intro hPreserves
  exact (by simpa [silentRewriteReceipt] using hPreserves.1)

/-- BBR-M11: plausible current output is insufficient when provenance was
silently deleted. -/
theorem BBR_M11_silent_rewrite_falsifier :
    PurchaseCompilation.currentView silentRewriteReceipt =
      PurchaseCompilation.currentView capitalization.compiledReceipt ∧
    ¬ PurchaseCompilation.PreservesPurchaseProvenance
      capitalization silentRewriteReceipt :=
  ⟨silent_rewrite_same_current_view, silent_rewrite_has_provenance_defect⟩

/-- The lawful record satisfies the full Phase-4 conclusion. -/
theorem capitalization_is_lawful :
    PurchaseCompilation.CapitalizationConclusion capitalization :=
  PurchaseCompilation.BBR_T3_purchase_compilation_capitalization capitalization

end BeforeBirds.Toys.Capitalization
