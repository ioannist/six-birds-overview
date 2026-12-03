import InterfacePrice.Repair.Budget
import InterfacePrice.Repair.Deterministic

/-!
# InterfacePrice.Repair.Front

The exact repair front combines Phase 1's Pareto quote with typed deterministic
repairs and budget-relative availability.
-/

universe u

namespace InterfacePrice

/-- A feasible discrete-repair candidate makes the global exact-repair quote
nonempty. -/
theorem exactRepairQuote_nonempty_of_admitted_discrete_candidate
    (family : CandidateFamilyContract Package)
    (discreteCandidate : InterfaceCandidate Package)
    (hDiscrete : family.Feasible discreteCandidate) :
    Nonempty (StructuralInterfaceQuote family) :=
  IP_T1_finite_structural_interface_quote_and_pareto_front family
    ⟨discreteCandidate, hDiscrete⟩

/-- IP-T2D: exact global availability and frozen-budget unavailability can be
carried simultaneously without contradiction. -/
theorem IP_T2D_global_availability_and_budget_unavailability
    (family : CandidateFamilyContract Package)
    (budget : InterfaceBudget)
    (candidate : InterfaceCandidate Package)
    (hCandidate : family.Feasible candidate)
    (hBudget : BudgetRelativeUnavailable family budget) :
    Nonempty (StructuralInterfaceQuote family) ∧
      BudgetAvailabilitySeparation family budget := by
  exact ⟨exactRepairQuote_nonempty_of_admitted_discrete_candidate
      family candidate hCandidate,
    ⟨⟨candidate, hCandidate⟩, hBudget⟩⟩

/-- Main IP-T2 normal form.  The generic theorem carries the quote/budget
separation; `IP_T2A`–`IP_T2C` and the discrete-law theorem supply the exact
repair semantics, while `Toys.Phase2` supplies the incomparable front. -/
theorem IP_T2_exact_repair_front_and_budget_relative_availability
    (family : CandidateFamilyContract Package)
    (budget : InterfaceBudget)
    (discreteCandidate : InterfaceCandidate Package)
    (hDiscrete : family.Feasible discreteCandidate)
    (hBudget : BudgetRelativeUnavailable family budget) :
    Nonempty (StructuralInterfaceQuote family) ∧
      GlobalRepairAvailable family ∧
      BudgetRelativeUnavailable family budget := by
  refine ⟨exactRepairQuote_nonempty_of_admitted_discrete_candidate
      family discreteCandidate hDiscrete, ?_, hBudget⟩
  exact ⟨discreteCandidate, hDiscrete⟩

end InterfacePrice
