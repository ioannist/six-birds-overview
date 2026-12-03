import QuotientAtlas.Deterministic.Repair
import QuotientAtlas.Core.Relation
import LessMore.Dynamics.StableEquiv

/-!
# QuotientAtlas.Deterministic.StableClosure

The least stable coarsening repeats the target-side identification step until a
single quotient relation is stable under the endomap.  It is not the same
construction as the source-refinement repair.
-/

namespace QuotientAtlas.Deterministic

universe u

abbrev RelContains := @LessMore.Dynamics.RelContains
abbrev FStable := @LessMore.Dynamics.FStable
abbrev StableClosureRel := @LessMore.Dynamics.StableClosureRel
abbrev StableQuotient := @LessMore.Dynamics.StableQuotient
abbrev StableClass := @LessMore.Dynamics.stableClass
abbrev StableDynamics := @LessMore.Dynamics.stableDynamics
/-- One target-side repair generator: retain the old relation and add the
images of old-equivalent pairs. -/
def StableStepGenerator {X : Type u} (F : X → X) (R : X → X → Prop)
    (a b : X) : Prop :=
  R a b ∨ ∃ x y : X, R x y ∧ a = F x ∧ b = F y

/-- One exact target-repair round, closed to an equivalence relation. -/
def OneStepStableRepair {X : Type} (F : X → X) (R : X → X → Prop) :
    Setoid X :=
  equivalenceClosure (StableStepGenerator F R)

/-- Every one-step repair identification belongs to the full stable closure. -/
theorem oneStepStableRepair_refines_stableClosure {X : Type}
    (F : X → X) (R : X → X → Prop) :
    SetoidRefines (OneStepStableRepair F R)
      { r := StableClosureRel F R,
        iseqv := LessMore.Dynamics.stableClosure_equivalence F R } := by
  intro a b h
  exact equivalenceClosure_minimal _
    { r := StableClosureRel F R,
      iseqv := LessMore.Dynamics.stableClosure_equivalence F R }
    (fun x y hxy => by
      rcases hxy with hbase | ⟨u, v, huv, rfl, rfl⟩
      · exact LessMore.Dynamics.StableClosureRel.base hbase
      · exact LessMore.Dynamics.StableClosureRel.step
          (LessMore.Dynamics.StableClosureRel.base huv)) h

/-- Stable closure contains the old relation. -/
theorem stableClosure_extensive :
    ∀ {X : Type} (F : X → X) (theta : X → X → Prop),
    LessMore.Dynamics.RelContains theta (LessMore.Dynamics.StableClosureRel F theta) :=
  LessMore.Dynamics.stableClosure_contains
/-- Stable closure is stable under the declared endomap. -/
theorem stableClosure_stable :
    ∀ {X : Type} (F : X → X) (theta : X → X → Prop),
    LessMore.Dynamics.FStable F (LessMore.Dynamics.StableClosureRel F theta) :=
  LessMore.Dynamics.stableClosure_stable
/-- Stable closure is least among stable equivalences containing the input. -/
theorem stableClosure_minimal :
    ∀ {X : Type} (F : X → X) (theta rho : X → X → Prop),
    Equivalence rho →
    LessMore.Dynamics.RelContains theta rho →
    LessMore.Dynamics.FStable F rho → LessMore.Dynamics.RelContains (LessMore.Dynamics.StableClosureRel F theta) rho :=
  LessMore.Dynamics.stableClosure_minimal
/-- Stable closure is monotone in the initial relation. -/
theorem stableClosure_monotone :
    ∀ {X : Type} (F : X → X) (theta phi : X → X → Prop),
    LessMore.Dynamics.RelContains theta phi →
    LessMore.Dynamics.RelContains (LessMore.Dynamics.StableClosureRel F theta)
    (LessMore.Dynamics.StableClosureRel F phi) :=
  LessMore.Dynamics.stableClosure_monotone
/-- Stable closure is idempotent. -/
theorem stableClosure_idempotent :
    ∀ {X : Type} (F : X → X) (theta : X → X → Prop) (x y : X),
    LessMore.Dynamics.StableClosureRel F (LessMore.Dynamics.StableClosureRel F theta) x y ↔
    LessMore.Dynamics.StableClosureRel F theta x y :=
  LessMore.Dynamics.stableClosure_idempotent
/-- The least stable quotient carries exact induced dynamics. -/
theorem stableQuotient_lawful :
    ∀ {X : Type} (F : X → X) (theta : X → X → Prop),
    LessMore.LawDescends (LessMore.Dynamics.stableClass F theta) F (LessMore.Dynamics.stableClass F theta) :=
  LessMore.Dynamics.stableQuotient_lawful
/-- QAT-T3 least-stable-coarsening face. -/
theorem QAT_T3_least_stable_coarsening {X : Type}
    (F : X → X) (R : X → X → Prop) :
    RelContains R (StableClosureRel F R) ∧
      FStable F (StableClosureRel F R) ∧
      (∀ S : X → X → Prop,
        Equivalence S → RelContains R S → FStable F S →
        RelContains (StableClosureRel F R) S) ∧
      LessMore.LawDescends (StableClass F R) F (StableClass F R) := by
  exact LessMore.Dynamics.least_stable_coarsening F R

/-- QAT-T3 combined statement: dual one-step repairs coexist with the least
iterated stable coarsening, but they occupy different quotient orders. -/
theorem QAT_T3_least_stable_coarsening_and_dual_repair
    {X Q Y R : Type} (endo : X → X) (theta : X → X → Prop)
    (q : X → Q) (F : X → Y) (r : Y → R) :
    (RelContains theta (StableClosureRel endo theta) ∧
      FStable endo (StableClosureRel endo theta)) ∧
    (LessMore.Coarsens (SourceRepair q F r) q ∧
      LessMore.LawDescends (SourceRepair q F r) F r ∧
      LessMore.Coarsens r (TargetRepairMap q F r) ∧
      LessMore.LawDescends q F (TargetRepairMap q F r)) := by
  exact ⟨⟨LessMore.Dynamics.stableClosure_contains endo theta,
      LessMore.Dynamics.stableClosure_stable endo theta⟩,
    LessMore.dual_repair_normal_form q F r⟩

end QuotientAtlas.Deterministic
