import ParetoGeometry.Front.Completeness
universe u v w

namespace ParetoGeometry.Front
variable {A : Type u} {C : Type v}

def withGoal (D : CandidateContext A C) (G : A → Prop) : CandidateContext A C :=
  {D with goal := G}

/-- Only feasibility is relaxed; cost meanings are fixed. -/
theorem front_relaxation (O : CostOrder C) (D E : CandidateContext A C)
    (xs : List A) (hfeas : ∀ a, D.Feasible a → E.Feasible a)
    (hcost : ∀ a, D.cost a = E.cost a) :
    ∀ a, Efficient O D xs a →
      ∃ b, Efficient O E xs b ∧ O.le (E.cost b) (D.cost a) := by
  intro a ha
  obtain ⟨b,hb,hba⟩ := PG_T0_min O E xs ⟨ha.mem,hfeas a ha.feasible⟩
  exact ⟨b,hb,by simpa only [hcost a] using hba⟩

theorem PG_T0_relax (O : CostOrder C) (D : CandidateContext A C)
    (xs : List A) (weak strong : A → Prop) (h : ∀ a, strong a → weak a) :
    FamilyBelow O D.cost (Efficient O (withGoal D weak) xs)
      (Efficient O (withGoal D strong) xs) := by
  intro a ha
  exact front_relaxation O (withGoal D strong) (withGoal D weak) xs
    (fun x hx => ⟨hx.1,hx.2.1,h x hx.2.2⟩) (fun _ => rfl) a ha

def atThreshold {L : Type w} (D : CandidateContext A C) (OL : CostOrder L)
    (loss : A → L) (eta : L) : CandidateContext A C :=
  withGoal D (fun a => D.goal a ∧ OL.le (loss a) eta)

theorem threshold_front_domination {L : Type w} (O : CostOrder C)
    (D : CandidateContext A C) (xs : List A) (OL : CostOrder L)
    (loss : A → L) (eta zeta : L) (h : OL.le eta zeta) :
    FamilyBelow O D.cost (Efficient O (atThreshold D OL loss zeta) xs)
      (Efficient O (atThreshold D OL loss eta) xs) := by
  exact PG_T0_relax O D xs _ _ (fun _ hx => ⟨hx.1,OL.trans hx.2 h⟩)

theorem feasible_budget_monotone (O : CostOrder C) (D : CandidateContext A C)
    (xs : List A) (b b' : C) (h : O.le b b') :
    Budgets O D xs b → Budgets O D xs b' := upward_mono O D.cost (Listed D xs) h
end ParetoGeometry.Front
