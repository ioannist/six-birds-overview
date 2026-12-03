import BeforeBirds.Laundering
import BeforeBirds.Toys.PurchaseTrichotomy
import BeforeBirds.Toys.Capitalization

/-!
# Phase-5 presentation controls and laundering countermodels

BBR-M13 is a lawful carrier renaming.  BBR-M12 and BBR-M14 keep the current
item/local/disposition view fixed while deleting or rewriting source, price,
audit, residual, version, observer, or historical-occurrence data.
-/
namespace BeforeBirds.Toys.PresentationLaundering

open BeforeBirds
open BeforeBirds.Toys.PurchaseSupport
open BeforeBirds.Toys.PurchaseTrichotomy

inductive RenamedItem where
  | foundation
  | capability
  deriving Repr, DecidableEq, BEq

def itemEquiv : Bijection Item RenamedItem where
  toFun
    | .base => .foundation
    | .extra => .capability
  invFun
    | .foundation => .base
    | .capability => .extra
  left_inv := by intro x; cases x <;> rfl
  right_inv := by intro x; cases x <;> rfl

def renamedIdentityClosure : PredicateClosure RenamedItem where
  apply := fun seed x => seed x
  extensive := by intro seed x hx; exact hx
  monotone := by intro seed target hst x hx; exact hst x hx
  idempotent := by intro seed x; rfl

def renamedTopClosure : PredicateClosure RenamedItem where
  apply := fun _ _ => True
  extensive := by intro seed x hx; trivial
  monotone := by intro seed target hst x hx; trivial
  idempotent := by intro seed x; constructor <;> intro h <;> trivial

def renamedBaseSeed : RenamedItem → Prop
  | .foundation => True
  | .capability => False

def renamedSourcePackage : TheoryPackage RenamedItem where
  packageId := 200
  name := "phase5-renamed-source"
  seed := renamedBaseSeed
  closure := renamedIdentityClosure
  internalStep := fun _ _ => False

def renamedTargetPackage : TheoryPackage RenamedItem where
  packageId := 201
  name := "phase5-renamed-target"
  seed := renamedBaseSeed
  closure := renamedTopClosure
  internalStep := fun _ _ => False

/-- BBR-M13 lawful positive control.  Only the carrier constructors are
renamed; every receipt namespace is left unchanged by an identity bijection. -/
def lawfulPresentation :
    SourcePreservingPresentationEquiv
      sourcePackage targetPackage renamedSourcePackage renamedTargetPackage
      Nat Nat Nat Nat Nat Nat Nat Nat where
  itemEquiv := itemEquiv
  sourceSeed_transport := by
    intro x
    cases x <;> rfl
  sourceClosure_transport := by
    intro seed x
    cases x <;>
      simp [renamedSourcePackage, sourcePackage, renamedIdentityClosure,
        identityClosure, Bijection.transport, itemEquiv]
  targetSeed_transport := by
    intro x
    cases x <;> rfl
  targetClosure_transport := by
    intro seed x
    cases x <;>
      simp [renamedTargetPackage, targetPackage, renamedTopClosure,
        topClosure, Bijection.transport, itemEquiv]
  «renaming» := ReceiptRenaming.identity
  localRenaming := LocalReceiptRenaming.identity Nat Nat Nat Nat
  sourcePackageId_transport := rfl
  targetPackageId_transport := rfl

def originalHistory : HistoricalReceipt Item Nat Nat Nat Nat where
  steps := [semanticEnrichedReceipt]

theorem original_purchase_occurs :
    HistoricalReceipt.Occurs semanticEnrichedReceipt originalHistory := by
  simp [HistoricalReceipt.Occurs, originalHistory]

def renamedPurchaseReceipt :=
  transportVerifiedPurchaseReceipt lawfulPresentation semanticPurchaseReceipt

def renamedHistory :=
  transportHistoricalReceipt lawfulPresentation.itemEquiv
    lawfulPresentation.localRenaming lawfulPresentation.renaming originalHistory

/-- The flagship theorem applies to the nontrivial carrier renaming. -/
theorem BBR_M13_lawful_carrier_renaming :
    NoPurchaseLaunderingConclusion lawfulPresentation semanticPurchaseReceipt
      originalHistory :=
  BBR_T7_no_purchase_laundering lawfulPresentation semanticPurchaseReceipt
    originalHistory original_purchase_occurs

theorem renamed_purchase_occurs :
    HistoricalReceipt.Occurs renamedPurchaseReceipt.receipt renamedHistory :=
  BBR_M13_lawful_carrier_renaming.transportedPurchaseOccurs

theorem renamed_capability_free : Free renamedTargetPackage .capability := by
  exact (lawfulPresentation.targetPackageEquiv.free_iff .extra).mpr
    extra_free_target

/-- A receipt with a positive, named observer makes observer laundering visible. -/
def observedOriginal : EnrichedReceipt Item Nat Nat Nat Nat :=
  { semanticEnrichedReceipt with attribution := observedAttribution }

def definitionLaundered : EnrichedReceipt Item Nat Nat Nat Nat :=
  { observedOriginal with sources := [] }

def priceLaundered : EnrichedReceipt Item Nat Nat Nat Nat :=
  { observedOriginal with price := PriceProfile.zero }

def residualLaundered : EnrichedReceipt Item Nat Nat Nat Nat :=
  { observedOriginal with historicalResiduals := [] }

def versionLaundered : EnrichedReceipt Item Nat Nat Nat Nat :=
  { observedOriginal with
      sources := [{ sourceEntry with version := "" }] }

def observerLaundered : EnrichedReceipt Item Nat Nat Nat Nat :=
  { observedOriginal with
      attribution := { observedAttribution with observer := none } }

def auditLaundered : EnrichedReceipt Item Nat Nat Nat Nat :=
  { observedOriginal with audits := [] }

def bridgeLaundered : EnrichedReceipt Item Nat Nat Nat Nat :=
  { observedOriginal with bridges := [] }

def nonclaimLaundered : EnrichedReceipt Item Nat Nat Nat Nat :=
  { observedOriginal with nonclaims := [] }

/-- Every candidate above has the same current use-facing projection. -/
theorem definition_same_current :
    currentReceiptView definitionLaundered = currentReceiptView observedOriginal := rfl

theorem price_same_current :
    currentReceiptView priceLaundered = currentReceiptView observedOriginal := rfl

theorem residual_same_current :
    currentReceiptView residualLaundered = currentReceiptView observedOriginal := rfl

theorem version_same_current :
    currentReceiptView versionLaundered = currentReceiptView observedOriginal := rfl

theorem observer_same_current :
    currentReceiptView observerLaundered = currentReceiptView observedOriginal := rfl

theorem audit_same_current :
    currentReceiptView auditLaundered = currentReceiptView observedOriginal := rfl

theorem bridge_same_current :
    currentReceiptView bridgeLaundered = currentReceiptView observedOriginal := rfl

theorem nonclaim_same_current :
    currentReceiptView nonclaimLaundered = currentReceiptView observedOriginal := rfl

/-- Source deletion is a definition-laundering witness. -/
theorem definition_genealogy_changed :
    ¬ PreservesExactGenealogy observedOriginal definitionLaundered := by
  intro h
  have hSources := congrArg GenealogySignature.sourceVersions h
  simp [PreservesExactGenealogy, genealogySignature, definitionLaundered,
    observedOriginal, semanticEnrichedReceipt, sourceEntry] at hSources

/-- Positive historical price cannot be rewritten to zero by presentation. -/
theorem price_genealogy_changed :
    ¬ PreservesExactGenealogy observedOriginal priceLaundered := by
  intro h
  have hPrice := congrArg GenealogySignature.price h
  simp [PreservesExactGenealogy, genealogySignature, priceLaundered,
    observedOriginal, semanticEnrichedReceipt, paidPrice, PriceProfile.zero] at hPrice

/-- Residual debt may not be deleted from an equivalent presentation. -/
theorem residual_genealogy_changed :
    ¬ PreservesExactGenealogy observedOriginal residualLaundered := by
  intro h
  have hResidual := congrArg GenealogySignature.residualSubjects h
  simp [PreservesExactGenealogy, genealogySignature, residualLaundered,
    observedOriginal, semanticEnrichedReceipt, residuals] at hResidual

/-- A named source version cannot be replaced by the empty version. -/
theorem version_genealogy_changed :
    ¬ PreservesExactGenealogy observedOriginal versionLaundered := by
  intro h
  have hVersion := congrArg GenealogySignature.sourceVersions h
  simp [PreservesExactGenealogy, genealogySignature, versionLaundered,
    observedOriginal, semanticEnrichedReceipt, sourceEntry] at hVersion

/-- Positive observer occupancy cannot be made anonymous by presentation. -/
theorem observer_genealogy_changed :
    ¬ PreservesExactGenealogy observedOriginal observerLaundered := by
  intro h
  have hObserver := congrArg GenealogySignature.observer h
  simp [PreservesExactGenealogy, genealogySignature, observerLaundered,
    observedOriginal, observedAttribution] at hObserver

/-- Audit deletion changes the protected genealogy. -/
theorem audit_genealogy_changed :
    ¬ PreservesExactGenealogy observedOriginal auditLaundered := by
  intro h
  have hAudit := congrArg GenealogySignature.auditLocations h
  simp [PreservesExactGenealogy, genealogySignature, auditLaundered,
    observedOriginal, semanticEnrichedReceipt, auditEntry] at hAudit

/-- Bridge deletion changes the protected genealogy. -/
theorem bridge_genealogy_changed :
    ¬ PreservesExactGenealogy observedOriginal bridgeLaundered := by
  intro h
  have hBridge := congrArg GenealogySignature.bridgeAddedHypotheses h
  simp [PreservesExactGenealogy, genealogySignature, bridgeLaundered,
    observedOriginal, semanticEnrichedReceipt, bridgeEntry] at hBridge

/-- Nonclaim deletion changes the protected genealogy. -/
theorem nonclaim_genealogy_changed :
    ¬ PreservesExactGenealogy observedOriginal nonclaimLaundered := by
  intro h
  have hNonclaim := congrArg GenealogySignature.nonclaimStatements h
  simp [PreservesExactGenealogy, genealogySignature, nonclaimLaundered,
    observedOriginal, semanticEnrichedReceipt, nonclaims] at hNonclaim

/-- BBR-M12: hiding the external source inside an apparently unchanged current
item is a purchase-laundering countermodel. -/
theorem BBR_M12_definition_laundering :
    PurchaseLaunderingWitness observedOriginal definitionLaundered :=
  ⟨definition_same_current, definition_genealogy_changed⟩

/-- Named exact countermodels for every Phase-5 protected coordinate. -/
theorem phase5_named_laundering_countermodels :
    PurchaseLaunderingWitness observedOriginal priceLaundered ∧
    PurchaseLaunderingWitness observedOriginal residualLaundered ∧
    PurchaseLaunderingWitness observedOriginal versionLaundered ∧
    PurchaseLaunderingWitness observedOriginal observerLaundered ∧
    PurchaseLaunderingWitness observedOriginal auditLaundered ∧
    PurchaseLaunderingWitness observedOriginal bridgeLaundered ∧
    PurchaseLaunderingWitness observedOriginal nonclaimLaundered :=
  ⟨⟨price_same_current, price_genealogy_changed⟩,
   ⟨residual_same_current, residual_genealogy_changed⟩,
   ⟨version_same_current, version_genealogy_changed⟩,
   ⟨observer_same_current, observer_genealogy_changed⟩,
   ⟨audit_same_current, audit_genealogy_changed⟩,
   ⟨bridge_same_current, bridge_genealogy_changed⟩,
   ⟨nonclaim_same_current, nonclaim_genealogy_changed⟩⟩

def observedHistory : HistoricalReceipt Item Nat Nat Nat Nat where
  steps := [observedOriginal]

def deletedHistory : HistoricalReceipt Item Nat Nat Nat Nat where
  steps := []

theorem observed_occurs :
    HistoricalReceipt.Occurs observedOriginal observedHistory := by
  simp [HistoricalReceipt.Occurs, observedHistory]

theorem deleted_history_loses_occurrence :
    ¬ HistoricalReceipt.Occurs observedOriginal deletedHistory := by
  simp [HistoricalReceipt.Occurs, deletedHistory]

/-- BBR-M14: identical current package content and current receipt view do not
imply identical genealogy or historical occurrence. -/
theorem BBR_M14_same_current_content_different_history :
    (∀ item, Free targetPackage item ↔ Free targetPackage item) ∧
    currentReceiptView observerLaundered = currentReceiptView observedOriginal ∧
    ¬ PreservesExactGenealogy observedOriginal observerLaundered ∧
    DeletesHistoricalOccurrence observedOriginal observedHistory deletedHistory := by
  refine ⟨?_, observer_same_current, observer_genealogy_changed, ?_⟩
  · intro item
    exact Iff.rfl
  · exact ⟨observed_occurs, deleted_history_loses_occurrence⟩

end BeforeBirds.Toys.PresentationLaundering
