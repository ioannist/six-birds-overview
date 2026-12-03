import QuotientAtlas.Core.Lens
import LessMore.Predicates

/-!
# QuotientAtlas.Core.Factorization

Project-owned names for Paper 1's reached-image factorization theorems.
-/

namespace QuotientAtlas

open SixBirdsIII

abbrev FactorsThroughImage := @LessMore.FactorsThrough
abbrev FiberConstantOn := @LessMore.FiberConstant
abbrev BoolDefinableBy := @LessMore.BoolDefinableBy
abbrev DefinablePredicate := @LessMore.DefinablePredicate
/-- A readout factors through a lens exactly when it is constant on fibers. -/
theorem factorization_iff_fiber_constancy {X Q Y : Type}
    (q : Lens X Q) (p : X → Y) :
    FiberConstantOn q p ↔ FactorsThroughImage q p :=
  LessMore.fiberConstant_iff_factorsThrough q p

/-- Compatibility spelling used by the Atlas documentation. -/
theorem factorization_iff_fiberConstant {X Q Y : Type}
    (q : Lens X Q) (p : X → Y) :
    FiberConstantOn q p ↔ FactorsThroughImage q p :=
  factorization_iff_fiber_constancy q p

/-- The factor on the reached image is unique. -/
theorem factor_unique_on_reached_image {X Q Y : Type}
    (q : Lens X Q) (p : X → Y)
    (pbar pbar' : ImageOf q → Y)
    (hpbar : ∀ x : X, pbar (qImage q x) = p x)
    (hpbar' : ∀ x : X, pbar' (qImage q x) = p x) :
    pbar = pbar' :=
  LessMore.factor_unique_on_image q p pbar pbar' hpbar hpbar'

/-- Coarsening cannot create a newly factorable readout. -/
theorem factorization_antitone_under_coarsening {X Q₁ Q₂ Y : Type}
    (fine : Lens X Q₁) (coarse : Lens X Q₂) (p : X → Y)
    (h : LessMore.Coarsens fine coarse) :
    FactorsThroughImage coarse p → FactorsThroughImage fine p :=
  LessMore.factorsThrough_of_coarsens fine coarse p h

/-- Compatibility spelling of factorization antitonicity. -/
theorem factorization_antitone {X Q₁ Q₂ Y : Type}
    (fine : Lens X Q₁) (coarse : Lens X Q₂) (p : X → Y)
    (h : Coarsens fine coarse) :
    FactorsThroughImage coarse p → FactorsThroughImage fine p :=
  factorization_antitone_under_coarsening fine coarse p h

/-- Boolean definability is antitone under coarsening. -/
theorem boolean_definability_antitone {X Q₁ Q₂ : Type}
    (fine : Lens X Q₁) (coarse : Lens X Q₂)
    (h : Coarsens fine coarse) (p : X → Bool) :
    BoolDefinableBy coarse p → BoolDefinableBy fine p :=
  LessMore.definable_antitone fine coarse h p

open LessMore in
/-- Boolean predicates on the reached image are in bijection with predicates
available through the lens. -/
theorem reached_predicate_bijection {X Q : Type} (q : Lens X Q) :
    Function.Bijective (LessMore.encodePredicate q) :=
  LessMore.finite_capacity_bijection q

end QuotientAtlas
