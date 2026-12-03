import ParetoGeometry.Front.Budgets
universe u v w

namespace ParetoGeometry.Front
variable {A : Type u} {C : Type v}

/-- Coverage is sufficient, not necessary for any one fortuitously correct
catalog optimum. The type has actual soundness and semantic coverage. -/
theorem PG_T0_complete (O : CostOrder C) (D : CandidateContext A C)
    (xs : List A) (full : CatalogCoverage D.valid xs) (a : A) :
    Efficient O D xs a ↔ SemanticEfficient O D a := by
  constructor
  · intro ha
    exact ⟨ha.feasible,fun b hb => ha.undominated b (full.complete b hb.1) hb⟩
  · intro ha
    exact ⟨full.complete a ha.feasible.1,ha.feasible,
      fun b _ hb => ha.undominated b hb⟩

theorem covered_budget_iff_semantic (O : CostOrder C) (D : CandidateContext A C)
    (xs : List A) (full : CatalogCoverage D.valid xs) (beta : C) :
    Budgets O D xs beta ↔ SemanticBudgets O D beta := by
  constructor
  · rintro ⟨a,ha,hc⟩; exact ⟨a,ha.2,hc⟩
  · rintro ⟨a,ha,hc⟩; exact ⟨a,⟨full.complete a ha.1,ha⟩,hc⟩

theorem omitted_valid_refutes_coverage (D : CandidateContext A C) (xs : List A)
    (a : A) (ha : D.valid a) (hm : a ∉ xs) : ¬ CatalogCoverage D.valid xs :=
  fun h => hm (h.complete a ha)

/-- No arbitrary family status is accepted in place of this constructive checker. -/
inductive CoverageDecision (valid : A → Prop) (xs : List A) where
  | complete (proof : CatalogCoverage valid xs)
  | invalid (a : A) (listed : a ∈ xs) (bad : ¬ valid a)
  | incomplete (a : A) (validWitness : valid a) (missing : a ∉ xs)

def checkCoverage [DecidableEq A] (E : FiniteEnumeration A)
    (valid : A → Prop) [DecidablePred valid] (xs : List A) : CoverageDecision valid xs :=
  match search (fun a => ¬ valid a) xs with
  | .found a ha hn => .invalid a ha hn
  | .absent hs =>
    match search (fun a => valid a ∧ a ∉ xs) E.values with
    | .found a _ hd => .incomplete a hd.1 hd.2
    | .absent hc => .complete {
        sound := by
          intro a ha
          by_cases h : valid a
          · exact h
          · exact False.elim (hs a ha h)
        complete := by
          intro a ha
          by_cases h : a ∈ xs
          · exact h
          · exact False.elim (hc a (E.covers a) ⟨ha,h⟩) }

/-- One-shot cost cofinality; no future-continuation conclusion belongs here. -/
def CostCofinal (O : CostOrder C) (D : CandidateContext A C) (ys : List A) : Prop :=
  ∀ a, D.Feasible a → ∃ b, Listed D ys b ∧ O.le (D.cost b) (D.cost a)

theorem cofinal_budget_iff (O : CostOrder C) (D : CandidateContext A C)
    (ys : List A) (hc : CostCofinal O D ys) (beta : C) :
    Budgets O D ys beta ↔ SemanticBudgets O D beta := by
  constructor
  · rintro ⟨a,ha,hc⟩; exact ⟨a,ha.2,hc⟩
  · rintro ⟨a,ha,hca⟩
    obtain ⟨b,hb,hba⟩ := hc a ha
    exact ⟨b,hb,O.trans hba hca⟩

/-- PG-T0.cofinal. Membership in the retained list is required in the reverse
implication. All cost comparisons use the same actual candidate meaning. -/
theorem PG_T0_cofinal (O : CostOrder C) (D : CandidateContext A C)
    (ys : List A) (hc : CostCofinal O D ys) (a : A) (ha : a ∈ ys) :
    Efficient O D ys a ↔ SemanticEfficient O D a := by
  constructor
  · intro hm
    refine ⟨hm.feasible,?_⟩
    intro b hb hbad
    obtain ⟨d,hd,hdb⟩ := hc b hb
    exact hm.undominated d hd.1 hd.2 (O.strict_of_le_of_strict hdb hbad)
  · intro hm
    exact ⟨ha,hm.feasible,fun b _ hb => hm.undominated b hb⟩

theorem cofinal_minimum_cost_witness (O : CostOrder C) (D : CandidateContext A C)
    (ys : List A) (hc : CostCofinal O D ys) (a : A)
    (ha : SemanticEfficient O D a) :
    ∃ b, Efficient O D ys b ∧ D.cost b = D.cost a := by
  classical
  obtain ⟨b,hb,hba⟩ := hc a ha.feasible
  have he : D.cost b = D.cost a := by
    by_cases hab : O.le (D.cost a) (D.cost b)
    · exact O.antisymm hba hab
    · exact False.elim (ha.undominated b hb.2 ⟨hba,hab⟩)
  have hs : SemanticEfficient O D b := by
    refine ⟨hb.2,?_⟩
    intro d hd hbad
    apply ha.undominated d hd
    simpa only [he] using hbad
  exact ⟨b,(PG_T0_cofinal O D ys hc b hb.1).2 hs,he⟩

/-- Finite source-catalog form for pruning relative to a known catalog. -/
def relativeContext (D : CandidateContext A C) (xs : List A) : CandidateContext A C where
  valid := fun a => a ∈ xs ∧ D.valid a
  defined := D.defined
  goal := D.goal
  cost := D.cost

theorem relativeContext_feasible (D : CandidateContext A C) (xs : List A) (a : A) :
    (relativeContext D xs).Feasible a ↔ Listed D xs a := by
  simp only [relativeContext,CandidateContext.Feasible,Listed]
  constructor
  · rintro ⟨⟨hm,hv⟩,hd,hg⟩; exact ⟨hm,hv,hd,hg⟩
  · rintro ⟨hm,hv,hd,hg⟩; exact ⟨⟨hm,hv⟩,hd,hg⟩
/-- Actual computed front of a covered finite universe is cost-cofinal. -/
theorem computedFront_costCofinal (O : CostOrder C) (D : CandidateContext A C)
    [DecidablePred D.Feasible] [DecidableRel O.le] (xs : List A)
    (full : CatalogCoverage D.valid xs) :
    CostCofinal O D (computedFront O D xs) := by
  intro a ha
  obtain ⟨m,hm,hle⟩ := PG_T0_min O D xs ⟨full.complete a ha.1,ha⟩
  exact ⟨m,⟨(computedFront_spec O D xs m).2 hm,hm.feasible⟩,hle⟩

end ParetoGeometry.Front
