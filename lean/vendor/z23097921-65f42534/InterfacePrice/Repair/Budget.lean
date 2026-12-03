import InterfacePrice.Quote.Pareto

/-!
# InterfacePrice.Repair.Budget

Budget-relative availability for a goal-indexed structural quote.  A budget is
an axis-wise upper bound; a candidate fits when its cost is no larger in every
coordinate.  This is deliberately distinct from a Paper-2 historical price.
-/

universe u

namespace InterfacePrice

/-- IP-D34: an interface budget is an upper-bound profile in the frozen
structural cost product. -/
abbrev InterfaceBudget := InterfaceCostProfile

/-- IP-D35: a candidate fits a budget exactly when its structural cost is
componentwise below the budget. -/
def BudgetFeasible
    (budget : InterfaceBudget)
    (candidate : InterfaceCandidate Package) : Prop :=
  candidate.cost.Dominates budget

/-- At least one goal-feasible candidate also fits the declared budget. -/
def BudgetRelativeAvailable
    (family : CandidateFamilyContract Package)
    (budget : InterfaceBudget) : Prop :=
  ∃ candidate, family.Feasible candidate ∧ BudgetFeasible budget candidate

/-- IP-D36: no admissible goal-satisfying candidate lies under the budget. -/
def BudgetRelativeUnavailable
    (family : CandidateFamilyContract Package)
    (budget : InterfaceBudget) : Prop :=
  ¬ BudgetRelativeAvailable family budget

/-- Goal-feasible repair exists without imposing a budget. -/
def GlobalRepairAvailable
    (family : CandidateFamilyContract Package) : Prop :=
  ∃ candidate, family.Feasible candidate

@[simp] theorem budgetRelativeUnavailable_iff
    (family : CandidateFamilyContract Package)
    (budget : InterfaceBudget) :
    BudgetRelativeUnavailable family budget ↔
      ¬ ∃ candidate, family.Feasible candidate ∧
        candidate.cost.Dominates budget :=
  Iff.rfl

/-- Loosening an axis-wise budget preserves availability. -/
theorem budgetRelativeAvailable_mono
    (family : CandidateFamilyContract Package)
    {tight loose : InterfaceBudget}
    (hBudget : tight.Dominates loose)
    (hAvailable : BudgetRelativeAvailable family tight) :
    BudgetRelativeAvailable family loose := by
  rcases hAvailable with ⟨candidate, hFeasible, hFits⟩
  exact ⟨candidate, hFeasible,
    InterfaceCostProfile.dominates_trans hFits hBudget⟩

/-- Tightening an unavailable budget preserves unavailability. -/
theorem budgetRelativeUnavailable_antitone
    (family : CandidateFamilyContract Package)
    {tight loose : InterfaceBudget}
    (hBudget : tight.Dominates loose)
    (hUnavailable : BudgetRelativeUnavailable family loose) :
    BudgetRelativeUnavailable family tight := by
  intro hAvailable
  exact hUnavailable (budgetRelativeAvailable_mono family hBudget hAvailable)

/-- Budget availability implies global availability; the converse is false and
is witnessed in `Toys.Phase2`. -/
theorem globalRepairAvailable_of_budgetRelativeAvailable
    (family : CandidateFamilyContract Package)
    (budget : InterfaceBudget)
    (h : BudgetRelativeAvailable family budget) :
    GlobalRepairAvailable family := by
  rcases h with ⟨candidate, hFeasible, _⟩
  exact ⟨candidate, hFeasible⟩

/-- A proof object for the exact distinction between global availability and
availability under a frozen budget. -/
structure BudgetAvailabilitySeparation
    (family : CandidateFamilyContract Package)
    (budget : InterfaceBudget) : Prop where
  globallyAvailable : GlobalRepairAvailable family
  unavailableUnderBudget : BudgetRelativeUnavailable family budget

end InterfacePrice
