import ParetoGeometry.Front.Finite
universe u v w

namespace ParetoGeometry.Front
variable {A : Type u} {C : Type v}

theorem upward_mono (O : CostOrder C) (cost : A → C) (P : A → Prop)
    {b b' : C} (h : O.le b b') : Upward O cost P b → Upward O cost P b' := by
  rintro ⟨a,ha,hab⟩
  exact ⟨a,ha,O.trans hab h⟩

/-- Works for arbitrary predicates, not merely finite fronts. -/
theorem familyBelow_iff_reverse_upward (O : CostOrder C) (cost : A → C)
    (P Q : A → Prop) : FamilyBelow O cost P Q ↔
      ∀ beta, Upward O cost Q beta → Upward O cost P beta := by
  constructor
  · intro h beta hb
    obtain ⟨a,ha,hc⟩ := hb
    obtain ⟨b,hb,hba⟩ := h a ha
    exact ⟨b,hb,O.trans hba hc⟩
  · intro h a ha
    exact h (cost a) ⟨a,ha,O.refl _⟩

theorem familyBelow_refl (O : CostOrder C) (cost : A → C) (P : A → Prop) :
    FamilyBelow O cost P P := fun a ha => ⟨a,ha,O.refl _⟩

theorem familyBelow_trans (O : CostOrder C) (cost : A → C) (P Q R : A → Prop)
    (hpq : FamilyBelow O cost P Q) (hqr : FamilyBelow O cost Q R) :
    FamilyBelow O cost P R := by
  intro a ha
  obtain ⟨b,hb,hba⟩ := hqr a ha
  obtain ⟨c,hc,hcb⟩ := hpq b hb
  exact ⟨c,hc,O.trans hcb hba⟩

/-- PG-T0.budgets: the exact candidate front represents every attainable budget. -/
theorem PG_T0_budgets (O : CostOrder C) (D : CandidateContext A C)
    (xs : List A) (beta : C) : Budgets O D xs beta ↔
      Upward O D.cost (Efficient O D xs) beta := by
  constructor
  · rintro ⟨a,ha,hc⟩
    obtain ⟨m,hm,hma⟩ := PG_T0_min O D xs ha
    exact ⟨m,hm,O.trans hma hc⟩
  · rintro ⟨m,hm,hc⟩
    exact ⟨m,⟨hm.mem,hm.feasible⟩,hc⟩

theorem computedFront_preserves_budgets (O : CostOrder C) (D : CandidateContext A C)
    [DecidablePred D.Feasible] [DecidableRel O.le] (xs : List A) (beta : C) :
    Budgets O D (computedFront O D xs) beta ↔ Budgets O D xs beta := by
  constructor
  · rintro ⟨a,ha,hc⟩
    have hm := (computedFront_spec O D xs a).1 ha.1
    exact ⟨a,⟨hm.mem,hm.feasible⟩,hc⟩
  · intro h
    obtain ⟨a,ha,hc⟩ := (PG_T0_budgets O D xs beta).1 h
    exact ⟨a,⟨(computedFront_spec O D xs a).2 ha,ha.feasible⟩,hc⟩

theorem frontBelow_iff_budget_reverse (O : CostOrder C) (D : CandidateContext A C)
    (xs ys : List A) : FamilyBelow O D.cost (Efficient O D xs) (Efficient O D ys) ↔
      ∀ beta, Budgets O D ys beta → Budgets O D xs beta := by
  rw [familyBelow_iff_reverse_upward]
  constructor
  · intro h beta hb
    exact (PG_T0_budgets O D xs beta).2 (h beta ((PG_T0_budgets O D ys beta).1 hb))
  · intro h beta hb
    exact (PG_T0_budgets O D xs beta).1 (h beta ((PG_T0_budgets O D ys beta).2 hb))

theorem budget_empty (O : CostOrder C) (D : CandidateContext A C) (beta : C) :
    ¬ Budgets O D [] beta := by
  rintro ⟨a,ha,_⟩
  simp [Listed] at ha
end ParetoGeometry.Front
