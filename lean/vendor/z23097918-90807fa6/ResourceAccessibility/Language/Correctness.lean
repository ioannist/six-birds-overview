import ResourceAccessibility.Language.Model
import ResourceAccessibility.Semantic.Factorization

namespace ResourceAccessibility.Language

open ExecutableModel
open ResourceAccessibility.Semantic

/-- A total denotation is correct for a descent problem when its reached-domain
function agrees with the source target. -/
def ProgramCorrect {X Q Y Oracle : Type}
    (p : DescentProblem X Q Y)
    (M : ExecutableModel (Reached p) Y Oracle) (o : Oracle) (code : M.Code)
    (run : ProgramDenotation M o code) : Prop :=
  Correct p run.function

/-- A public descent implementation contains code, its chosen total denotation,
its semantic correctness proof, and a finite operational bound. -/
structure DescentImplementation {X Q Y Oracle : Type}
    (p : DescentProblem X Q Y)
    (M : ExecutableModel (Reached p) Y Oracle) (o : Oracle) where
  code : M.Code
  run : FiniteCostRun M o code
  correct : ProgramCorrect p M o code run.denotation

/-- Existence of at least one correctly evaluated finite-cost public program. -/
def HasFiniteImplementation {X Q Y Oracle : Type}
    (p : DescentProblem X Q Y)
    (M : ExecutableModel (Reached p) Y Oracle) (o : Oracle) : Prop :=
  Nonempty (DescentImplementation p M o)

/-- Finite-cost functional completeness on one reached descent problem. -/
def FiniteCostFunctionalCompleteness {X Q Y Oracle : Type}
    (p : DescentProblem X Q Y)
    (M : ExecutableModel (Reached p) Y Oracle) (o : Oracle) : Prop :=
  ∀ f : PublicFactor p, Correct p f →
    ∃ impl : DescentImplementation p M o, impl.run.denotation.function = f

/-- Every correct implementation carries a semantic factor. -/
theorem implementation_implies_factors {X Q Y Oracle : Type}
    {p : DescentProblem X Q Y}
    {M : ExecutableModel (Reached p) Y Oracle} {o : Oracle}
    (impl : DescentImplementation p M o) : Factors p := by
  exact ⟨impl.run.denotation.function, impl.correct⟩

end ResourceAccessibility.Language
