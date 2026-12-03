import Std
import LessMore.Factorization
import QuotientAtlas.Tolerance.Basic

/-!
# Paper 9: Phase-0 data contract

Only definitions and elementary field-projection checks are introduced here.
No TDR-T0--TDR-T13 theorem is asserted complete. Finite optimization and finite
choice constructors are the Phase-1/2 obligations, not assumed fields here.
-/

namespace ToleranceDescent

/-- Enumerated finite data, including the empty carrier, without global choice. -/
structure FiniteEnumeration (X : Type) where
  elements : List X
  nodup : elements.Nodup
  complete : ∀ x : X, x ∈ elements

/-- Use the exact reached subtype already owned by Paper 1/Foundations III. -/
abbrev Reached {X Q : Type} (q : X → Q) : Type := SixBirdsIII.ImageOf q

def reachedMap {X Q : Type} (q : X → Q) (x : X) : Reached q :=
  SixBirdsIII.qImage q x

/-- Finite source and per-reached-fiber center catalogs. No feasibility or
optimality is assumed. The ambient target need not be finite in this record. -/
structure FiniteCenterPackage (X Q R : Type) where
  source : FiniteEnumeration X
  q : X → Q
  h : X → R
  centers : Reached q → List R
  centersNodup : ∀ c, (centers c).Nodup

def Allowed {X Q R : Type} (P : FiniteCenterPackage X Q R)
    (c : Reached P.q) (v : R) : Prop := v ∈ P.centers c

/-- Target tolerance: reflexive and symmetric, with no transitivity assumption. -/
abbrev Tolerance (R : Type) := QuotientAtlas.Tolerance.ToleranceRel R

/-- Primary optimization also permits a nonsymmetric nonnegative loss.
The diameter theorem will instead require the stronger distance structures. -/
structure NonnegativeLoss (C X : Type) where
  loss : C → X → Rat
  nonnegative : ∀ c x, 0 ≤ loss c x

structure RationalDissimilarity (R : Type) where
  dist : R → R → Rat
  nonnegative : ∀ a b, 0 ≤ dist a b
  self : ∀ a, dist a a = 0
  symmetric : ∀ a b, dist a b = dist b a

structure RationalPseudometric (R : Type) extends RationalDissimilarity R where
  triangle : ∀ a b c, dist a c ≤ dist a b + dist b c

structure RationalMetric (R : Type) extends RationalPseudometric R where
  separates : ∀ a b, dist a b = 0 → a = b

/-- Nonnegative threshold data; malformed negative thresholds are not repaired. -/
structure RadiusThreshold where
  value : Rat
  nonnegative : 0 ≤ value

inductive ChoiceRegime where
  | independentPerFiber
  | coupledWholeFactor
  deriving Repr, DecidableEq

inductive RepairOrder where
  | toleranceInclusion
  | equivalenceInclusion
  | sourceRefinement
  | targetCoarsening
  | radius
  | edgeCount
  | structuralCostProfile
  | historicalAcquisition
  deriving Repr, DecidableEq

inductive FormalGrade where
  | contractFrozenUnproved
  | writtenUncompiled
  | kernelVerified
  | externalPaperOnly
  deriving Repr, DecidableEq

inductive CompletenessGrade where
  | notClaimed
  | certifiedComplete
  | certifiedIncomplete
  deriving Repr, DecidableEq

/-- Honest Phase-0 admission gate, not a substitute for a semantic completeness
proof. Later global optimality also requires the actual complete certificate. -/
def allowsGlobalClaim : CompletenessGrade → Bool
  | .certifiedComplete => true
  | _ => false

end ToleranceDescent
