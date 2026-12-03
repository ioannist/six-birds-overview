import InterfacePrice.Moves
import InterfacePrice.Quote.Pareto
import InterfacePrice.Adapters.LessMore
import InterfacePrice.Adapters.QuotientAtlas
import InterfacePrice.Adapters.FoundationsIV

/-!
# InterfacePrice.Repair.Deterministic

Typed adapters for the three canonical deterministic repair directions.  The
mathematical ownership of source repair and target repair remains with Paper 1
/ Foundations IV, and the least stable coarsening remains with Papers 1 and 3.
-/

namespace InterfacePrice

/-- The maximally informative source interface. -/
def discreteSourceLens (X : Type) : X → X := id

/-- The discrete source interface refines every source lens. -/
theorem discreteSourceLens_refines_every_lens
    {X Q : Type} (q : X → Q) :
    LessMore.Coarsens (discreteSourceLens X) q := by
  apply LessMore.kernelRefines_implies_coarsens
  intro x x' h
  exact congrArg q h

/-- Exact deterministic repair always exists when the discrete source lens is
admitted.  No finiteness assumption is needed for this logical statement. -/
theorem discreteSourceLens_lawful
    {X Y R : Type} (F : X → Y) (r : Y → R) :
    LessMore.LawDescends (discreteSourceLens X) F r := by
  apply (LessMore.lawDescends_iff_noSplitPair
    (discreteSourceLens X) F r).2
  intro x x' h
  exact congrArg (fun z => r (F z)) h

/-- IP-T2A: Paper-1 source repair is lawful, retains the old source lens, and
is minimal among packages that retain the old lens and carry the target law. -/
theorem IP_T2A_source_history_refinement_lawful_and_minimal
    {X Q Y R : Type}
    (q : X → Q) (F : X → Y) (r : Y → R) :
    LessMore.Coarsens (LessMore.sourceRepair q F r) q ∧
    LessMore.LawDescends (LessMore.sourceRepair q F r) F r ∧
    (∀ (S : Type) (package : X → S),
      LessMore.FactorsThrough package q →
      LessMore.LawDescends package F r →
      LessMore.Coarsens package (LessMore.sourceRepair q F r)) := by
  refine ⟨LessMore.source_repair_retains q F r,
    LessMore.source_repair_lawful q F r, ?_⟩
  intro S package hRetains hCarries
  exact LessMore.source_repair_minimal q F r package hRetains hCarries

/-- IP-T2B: Paper-1 target repair is lawful, coarsens the target readout, and
is finest among target coarsenings that make descent lawful. -/
theorem IP_T2B_target_coarsening_lawful_and_minimal
    {X Q Y R : Type}
    (q : X → Q) (F : X → Y) (r : Y → R) :
    LessMore.Coarsens r (LessMore.targetRepairMap q F r) ∧
    LessMore.LawDescends q F (LessMore.targetRepairMap q F r) ∧
    (∀ (C : Type) (c : R → C),
      LessMore.LawDescends q F (fun y => c (r y)) →
      LessMore.Coarsens (LessMore.targetRepairMap q F r)
        (fun y => c (r y))) := by
  refine ⟨LessMore.target_repair_coarsens q F r,
    LessMore.target_repair_lawful q F r, ?_⟩
  intro C c hDescends
  exact LessMore.target_repair_minimal_order q F r c hDescends

/-- IP-T2C: the Paper-1/Paper-3 stable source coarsening contains the original
relation, is stable, is least among stable equivalences containing it, and
carries exact quotient dynamics. -/
theorem IP_T2C_stable_source_coarsening_lawful_and_minimal
    {X : Type} (F : X → X) (theta : X → X → Prop) :
    LessMore.Dynamics.RelContains theta
      (LessMore.Dynamics.StableClosureRel F theta) ∧
    LessMore.Dynamics.FStable F
      (LessMore.Dynamics.StableClosureRel F theta) ∧
    (∀ rho : X → X → Prop,
      Equivalence rho →
      LessMore.Dynamics.RelContains theta rho →
      LessMore.Dynamics.FStable F rho →
      LessMore.Dynamics.RelContains
        (LessMore.Dynamics.StableClosureRel F theta) rho) ∧
    LessMore.LawDescends
      (LessMore.Dynamics.stableClass F theta) F
      (LessMore.Dynamics.stableClass F theta) :=
  QuotientAtlas.Deterministic.QAT_T3_least_stable_coarsening F theta

/-- A package rewrite is not silently reclassified as an interface-only move.
The receipt names the actual operator change and the historical acquisition
coordinates needed to license it. -/
structure OperatorRewriteReceipt (X : Type) where
  receiptId : String
  sourcePackageId : String
  targetPackageId : String
  sourceId : String
  bridgeId : String
  auditId : String
  originalOperator : X → X
  rewrittenOperator : X → X
  changedStates : List X
  historicalPurchaseRequired : Bool
  nonclaims : List String

namespace OperatorRewriteReceipt

/-- Minimal structural validity for the Phase-2 rewrite receipt. -/
def WellFormed (receipt : OperatorRewriteReceipt X) : Prop :=
  nonblank receipt.receiptId ∧
  nonblank receipt.sourcePackageId ∧
  nonblank receipt.targetPackageId ∧
  nonblank receipt.sourceId ∧
  nonblank receipt.bridgeId ∧
  nonblank receipt.auditId ∧
  receipt.changedStates ≠ [] ∧
  receipt.historicalPurchaseRequired = true ∧
  receipt.nonclaims ≠ []

/-- A well-formed operator-rewrite receipt carries the explicit historical
purchase gate. -/
theorem wellFormed_carries_historical_purchase
    (receipt : OperatorRewriteReceipt X)
    (h : receipt.WellFormed) :
    receipt.historicalPurchaseRequired = true :=
  by
    rcases h with ⟨_, _, _, _, _, _, _, hPurchase, _⟩
    exact hPurchase

end OperatorRewriteReceipt

/-- A lawful operator rewrite combines a well-formed purchase receipt with the
actual exact descent theorem for the rewritten operator. -/
structure ReceiptedOperatorRewrite
    {X Q : Type} (q : X → Q) where
  receipt : OperatorRewriteReceipt X
  receiptWellFormed : receipt.WellFormed
  rewrittenLawful : LessMore.LawDescends q receipt.rewrittenOperator q

end InterfacePrice
