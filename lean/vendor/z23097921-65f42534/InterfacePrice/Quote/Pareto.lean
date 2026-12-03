import InterfacePrice.Quote.Core

/-!
# InterfacePrice.Quote.Pareto

Finite existence and antichain theorems for goal-feasible structural quotes.
-/

universe u

namespace InterfacePrice

/-- Pareto minimality in a finite list with an independent feasibility
predicate. -/
structure ParetoMinimalIn {Candidate : Type u}
    (cost : Candidate → InterfaceCostProfile)
    (feasible : Candidate → Prop)
    (candidates : List Candidate)
    (candidate : Candidate) : Prop where
  mem : candidate ∈ candidates
  feasibleWitness : feasible candidate
  undominated :
    ∀ other, other ∈ candidates → feasible other →
      ¬ (cost other).StrictlyDominates (cost candidate)

/-- Every nonempty finite feasible family has a Pareto-minimal member. -/
theorem exists_paretoMinimal_of_exists_feasible {Candidate : Type u}
    (cost : Candidate → InterfaceCostProfile)
    (feasible : Candidate → Prop) :
    ∀ candidates : List Candidate,
      (∃ candidate, candidate ∈ candidates ∧ feasible candidate) →
      ∃ candidate, ParetoMinimalIn cost feasible candidates candidate := by
  classical
  intro candidates
  induction candidates with
  | nil =>
      rintro ⟨candidate, hMem, _⟩
      exact False.elim (by simpa using hMem)
  | cons head tail ih =>
      intro hExists
      by_cases hHeadFeasible : feasible head
      · by_cases hTailExists :
          ∃ candidate, candidate ∈ tail ∧ feasible candidate
        · rcases ih hTailExists with ⟨minimal, hMinimal⟩
          by_cases hHeadDominates :
              (cost head).StrictlyDominates (cost minimal)
          · refine ⟨head, ?_⟩
            refine ⟨by simp, hHeadFeasible, ?_⟩
            intro other hOtherMem hOtherFeasible hOtherHead
            have hCases : other = head ∨ other ∈ tail := by
              simpa using hOtherMem
            rcases hCases with hEq | hTailMem
            · subst other
              exact InterfaceCostProfile.strictlyDominates_irrefl
                (cost head) hOtherHead
            · have hOtherMinimal :
                  (cost other).StrictlyDominates (cost minimal) :=
                InterfaceCostProfile.strictlyDominates_trans
                  hOtherHead hHeadDominates
              exact hMinimal.undominated other hTailMem hOtherFeasible
                hOtherMinimal
          · refine ⟨minimal, ?_⟩
            refine ⟨by simp [hMinimal.mem], hMinimal.feasibleWitness, ?_⟩
            intro other hOtherMem hOtherFeasible hOtherMinimal
            have hCases : other = head ∨ other ∈ tail := by
              simpa using hOtherMem
            rcases hCases with hEq | hTailMem
            · subst other
              exact hHeadDominates hOtherMinimal
            · exact hMinimal.undominated other hTailMem hOtherFeasible
                hOtherMinimal
        · refine ⟨head, ?_⟩
          refine ⟨by simp, hHeadFeasible, ?_⟩
          intro other hOtherMem hOtherFeasible hOtherHead
          have hCases : other = head ∨ other ∈ tail := by
            simpa using hOtherMem
          rcases hCases with hEq | hTailMem
          · subst other
            exact InterfaceCostProfile.strictlyDominates_irrefl
              (cost head) hOtherHead
          · exact hTailExists ⟨other, hTailMem, hOtherFeasible⟩
      · have hTailExists :
          ∃ candidate, candidate ∈ tail ∧ feasible candidate := by
          rcases hExists with ⟨candidate, hMem, hFeasible⟩
          have hCases : candidate = head ∨ candidate ∈ tail := by
            simpa using hMem
          rcases hCases with hEq | hTailMem
          · subst candidate
            exact False.elim (hHeadFeasible hFeasible)
          · exact ⟨candidate, hTailMem, hFeasible⟩
        rcases ih hTailExists with ⟨minimal, hMinimal⟩
        refine ⟨minimal, ?_⟩
        refine ⟨by simp [hMinimal.mem], hMinimal.feasibleWitness, ?_⟩
        intro other hOtherMem hOtherFeasible hOtherMinimal
        have hCases : other = head ∨ other ∈ tail := by
          simpa using hOtherMem
        rcases hCases with hEq | hTailMem
        · subst other
          exact False.elim (hHeadFeasible hOtherFeasible)
        · exact hMinimal.undominated other hTailMem hOtherFeasible
            hOtherMinimal

/-- Distinct Pareto minima cannot strictly dominate one another. -/
theorem pareto_minima_form_antichain {Candidate : Type u}
    (cost : Candidate → InterfaceCostProfile)
    (feasible : Candidate → Prop)
    (candidates : List Candidate)
    {first second : Candidate}
    (hFirst : ParetoMinimalIn cost feasible candidates first)
    (hSecond : ParetoMinimalIn cost feasible candidates second) :
    ¬ (cost first).StrictlyDominates (cost second) :=
  hSecond.undominated first hFirst.mem hFirst.feasibleWitness

/-- Distinct price profiles of two Pareto minima are incomparable. -/
theorem pareto_minima_incomparable_of_ne_cost {Candidate : Type u}
    (cost : Candidate → InterfaceCostProfile)
    (feasible : Candidate → Prop)
    (candidates : List Candidate)
    {first second : Candidate}
    (hFirst : ParetoMinimalIn cost feasible candidates first)
    (hSecond : ParetoMinimalIn cost feasible candidates second)
    (hCost : cost first ≠ cost second) :
    InterfaceCostProfile.Incomparable (cost first) (cost second) := by
  constructor
  · intro hDominates
    exact hSecond.undominated first hFirst.mem hFirst.feasibleWitness
      ⟨hDominates, hCost⟩
  · intro hDominates
    have hNe : cost second ≠ cost first := fun h => hCost h.symm
    exact hFirst.undominated second hSecond.mem hSecond.feasibleWitness
      ⟨hDominates, hNe⟩

/-- Family-indexed Pareto-minimal candidate. -/
def ParetoMinimalCandidate
    (family : CandidateFamilyContract Package)
    (candidate : InterfaceCandidate Package) : Prop :=
  ParetoMinimalIn
    InterfaceCandidate.cost family.Feasible family.candidates candidate

/-- A structural quote is the subtype of Pareto-minimal feasible candidates,
therefore indexed by one exact candidate family and its exact goal. -/
abbrev StructuralInterfaceQuote
    (family : CandidateFamilyContract Package) :=
  { candidate : InterfaceCandidate Package //
      ParetoMinimalCandidate family candidate }

/-- IP-T1 existence half. -/
theorem structuralInterfaceQuote_nonempty
    (family : CandidateFamilyContract Package)
    (hFeasible : ∃ candidate, family.Feasible candidate) :
    Nonempty (StructuralInterfaceQuote family) := by
  rcases hFeasible with ⟨candidate, hCandidate⟩
  rcases exists_paretoMinimal_of_exists_feasible
      InterfaceCandidate.cost family.Feasible family.candidates
      ⟨candidate, hCandidate.1, hCandidate⟩ with
    ⟨minimal, hMinimal⟩
  exact ⟨⟨minimal, hMinimal⟩⟩

/-- IP-T1 antichain half. -/
theorem structuralQuote_minima_form_antichain
    (family : CandidateFamilyContract Package)
    (first second : StructuralInterfaceQuote family) :
    ¬ first.val.cost.StrictlyDominates second.val.cost :=
  pareto_minima_form_antichain
    InterfaceCandidate.cost family.Feasible family.candidates
    first.property second.property

/-- IP-T1 incomparable-profile half. -/
theorem structuralQuote_distinct_costs_incomparable
    (family : CandidateFamilyContract Package)
    (first second : StructuralInterfaceQuote family)
    (hCost : first.val.cost ≠ second.val.cost) :
    InterfaceCostProfile.Incomparable first.val.cost second.val.cost :=
  pareto_minima_incomparable_of_ne_cost
    InterfaceCandidate.cost family.Feasible family.candidates
    first.property second.property hCost

/-- The full Phase-1 finite structural-quote theorem. -/
theorem IP_T1_finite_structural_interface_quote_and_pareto_front
    (family : CandidateFamilyContract Package)
    (hFeasible : ∃ candidate, family.Feasible candidate) :
    Nonempty (StructuralInterfaceQuote family) :=
  structuralInterfaceQuote_nonempty family hFeasible

end InterfacePrice
