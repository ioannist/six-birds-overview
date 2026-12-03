import ResourceAccessibility.Language.Correctness

namespace ResourceAccessibility.Cost

open ResourceAccessibility.Semantic
open ResourceAccessibility.Language

/-- A profile is a genuine least descent profile when it is realized and lies
below every other correct implementation profile.  Such a least element need
not exist in the componentwise order; Phase 2 therefore uses Pareto fronts. -/
def IsLeastDescentProfile {X Q Y Oracle : Type}
    (p : DescentProblem X Q Y)
    (M : ExecutableModel (Reached p) Y Oracle) (o : Oracle)
    (profile : ResourceProfile) : Prop :=
  (∃ impl : DescentImplementation p M o, impl.run.bound.profile = profile) ∧
  (∀ impl : DescentImplementation p M o, profile ≤ impl.run.bound.profile)

/-- Certified finite or typed-infinite descent-cost outcomes. -/
inductive DescentCost {X Q Y Oracle : Type}
    (p : DescentProblem X Q Y)
    (M : ExecutableModel (Reached p) Y Oracle) (o : Oracle) where
  | finiteLeast (profile : ResourceProfile)
      (least : IsLeastDescentProfile p M o profile)
  | infinityNoFactor (proof : ¬ Factors p)
  | infinityNoCode (factor : Factors p)
      (proof : ¬ HasFiniteImplementation p M o)

namespace DescentCost

variable {X Q Y Oracle : Type}
variable {p : DescentProblem X Q Y}
variable {M : ExecutableModel (Reached p) Y Oracle} {o : Oracle}

def toExtendedCost : DescentCost p M o → ExtendedCost
  | .finiteLeast profile _ => .finite profile
  | .infinityNoFactor _ => .infinity .noSemanticFactor
  | .infinityNoCode _ _ => .infinity .noCodeInLanguage

end DescentCost

end ResourceAccessibility.Cost
