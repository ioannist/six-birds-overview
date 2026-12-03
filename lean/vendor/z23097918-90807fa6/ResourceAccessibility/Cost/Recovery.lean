import ResourceAccessibility.Cost.ExtendedNat

namespace ResourceAccessibility.Cost

open ResourceAccessibility.Semantic
open ResourceAccessibility.Language

/-- Sound execution: every finite-cost public implementation supplies a factor. -/
theorem finite_implementation_implies_factor {X Q Y Oracle : Type}
    {p : DescentProblem X Q Y}
    {M : ExecutableModel (Reached p) Y Oracle} {o : Oracle}
    (h : HasFiniteImplementation p M o) : Factors p := by
  rcases h with ⟨impl⟩
  exact implementation_implies_factors impl

/-- Functional completeness turns every factor into a finite-cost implementation. -/
theorem factor_implies_finite_implementation_of_complete {X Q Y Oracle : Type}
    {p : DescentProblem X Q Y}
    {M : ExecutableModel (Reached p) Y Oracle} {o : Oracle}
    (complete : FiniteCostFunctionalCompleteness p M o)
    (factor : Factors p) : HasFiniteImplementation p M o := by
  rcases factor with ⟨f, hf⟩
  rcases complete f hf with ⟨impl, _⟩
  exact ⟨impl⟩

/-- RGA-T2: finite-cost access is equivalent to semantic factorization exactly
under the explicit finite-cost functional-completeness gate. -/
theorem RGA_T2_finite_cost_recovery_boundary {X Q Y Oracle : Type}
    {p : DescentProblem X Q Y}
    {M : ExecutableModel (Reached p) Y Oracle} {o : Oracle}
    (complete : FiniteCostFunctionalCompleteness p M o) :
    HasFiniteImplementation p M o ↔ Factors p := by
  constructor
  · exact finite_implementation_implies_factor
  · exact factor_implies_finite_implementation_of_complete complete

/-- Equivalent negative form of the gated recovery theorem. -/
theorem no_finite_implementation_iff_no_factor_of_complete {X Q Y Oracle : Type}
    {p : DescentProblem X Q Y}
    {M : ExecutableModel (Reached p) Y Oracle} {o : Oracle}
    (complete : FiniteCostFunctionalCompleteness p M o) :
    (¬ HasFiniteImplementation p M o) ↔ ¬ Factors p := by
  exact not_congr (RGA_T2_finite_cost_recovery_boundary complete)

/-- No semantic factor always blocks a sound public implementation, without a
completeness assumption. -/
theorem no_factor_implies_no_finite_implementation {X Q Y Oracle : Type}
    {p : DescentProblem X Q Y}
    {M : ExecutableModel (Reached p) Y Oracle} {o : Oracle}
    (h : ¬ Factors p) : ¬ HasFiniteImplementation p M o := by
  intro himpl
  exact h (finite_implementation_implies_factor himpl)

end ResourceAccessibility.Cost
