import ParetoGeometry.Candidates

/-! Generic Phase-1 finite fronts. Lower cost is better; candidate equality is
not cost equality. Nothing in this module presumes executable feasibility. -/
universe u v w

namespace ParetoGeometry
namespace CostOrder
variable {C : Type u}
theorem strict_trans (O : CostOrder C) {a b c : C}
    (hab : O.Strict a b) (hbc : O.Strict b c) : O.Strict a c := by
  exact ⟨O.trans hab.1 hbc.1, fun hca => hab.2 (O.trans hbc.1 hca)⟩
theorem strict_of_le_of_strict (O : CostOrder C) {a b c : C}
    (hab : O.le a b) (hbc : O.Strict b c) : O.Strict a c := by
  exact ⟨O.trans hab hbc.1, fun hca => hbc.2 (O.trans hca hab)⟩
theorem strict_of_strict_of_le (O : CostOrder C) {a b c : C}
    (hab : O.Strict a b) (hbc : O.le b c) : O.Strict a c := by
  exact ⟨O.trans hab.1 hbc, fun hca => hab.2 (O.trans hbc hca)⟩
theorem strict_iff_le_ne (O : CostOrder C) (a b : C) :
    O.Strict a b ↔ O.le a b ∧ a ≠ b := by
  constructor
  · rintro ⟨hab,hn⟩
    refine ⟨hab,?_⟩
    intro he
    subst b
    exact hn (O.refl a)
  · rintro ⟨hab,hn⟩
    exact ⟨hab,fun hba => hn (O.antisymm hab hba)⟩
end CostOrder

namespace Front
variable {A : Type u} {C : Type v}

def Listed (D : CandidateContext A C) (xs : List A) (a : A) : Prop :=
  a ∈ xs ∧ D.Feasible a

structure Efficient (O : CostOrder C) (D : CandidateContext A C)
    (xs : List A) (a : A) : Prop where
  mem : a ∈ xs
  feasible : D.Feasible a
  undominated : ∀ b, b ∈ xs → D.Feasible b → ¬ O.Strict (D.cost b) (D.cost a)

structure SemanticEfficient (O : CostOrder C) (D : CandidateContext A C)
    (a : A) : Prop where
  feasible : D.Feasible a
  undominated : ∀ b, D.Feasible b → ¬ O.Strict (D.cost b) (D.cost a)

/-- A front is candidate-valued. This subtype does not collapse equal prices. -/
abbrev CandidateFront (O : CostOrder C) (D : CandidateContext A C) (xs : List A) :=
  {a : A // Efficient O D xs a}

def ValueFront (O : CostOrder C) (D : CandidateContext A C) (xs : List A) (v : C) : Prop :=
  ∃ a, Efficient O D xs a ∧ D.cost a = v

/-- Predicate form covers different finite catalogs and already-filtered fronts. -/
def FamilyBelow (O : CostOrder C) (cost : A → C) (P Q : A → Prop) : Prop :=
  ∀ a, Q a → ∃ b, P b ∧ O.le (cost b) (cost a)

def Upward (O : CostOrder C) (cost : A → C) (P : A → Prop) (budget : C) : Prop :=
  ∃ a, P a ∧ O.le (cost a) budget

def Budgets (O : CostOrder C) (D : CandidateContext A C) (xs : List A) : C → Prop :=
  Upward O D.cost (Listed D xs)

def SemanticBudgets (O : CostOrder C) (D : CandidateContext A C) : C → Prop :=
  Upward O D.cost D.Feasible

theorem efficient_no_strict (O : CostOrder C) (D : CandidateContext A C)
    {xs : List A} {a b : A} (ha : Efficient O D xs a) (hb : Efficient O D xs b) :
    ¬ O.Strict (D.cost a) (D.cost b) := hb.undominated a ha.mem ha.feasible

theorem efficient_comparable_equal (O : CostOrder C) (D : CandidateContext A C)
    {xs : List A} {a b : A} (ha : Efficient O D xs a) (hb : Efficient O D xs b)
    (hle : O.le (D.cost a) (D.cost b)) : D.cost a = D.cost b := by
  classical
  by_cases hba : O.le (D.cost b) (D.cost a)
  · exact O.antisymm hle hba
  · exact False.elim (hb.undominated a ha.mem ha.feasible ⟨hle,hba⟩)

theorem efficient_distinct_values_incomparable (O : CostOrder C)
    (D : CandidateContext A C) {xs : List A} {a b : A}
    (ha : Efficient O D xs a) (hb : Efficient O D xs b)
    (hne : D.cost a ≠ D.cost b) : O.Incomparable (D.cost a) (D.cost b) := by
  exact ⟨fun h => hne (efficient_comparable_equal O D ha hb h),
    fun h => hne (efficient_comparable_equal O D hb ha h).symm⟩

theorem equal_cost_retains_candidate (O : CostOrder C) (D : CandidateContext A C)
    {xs : List A} {a b : A} (ha : Efficient O D xs a)
    (hb : Listed D xs b) (he : D.cost b = D.cost a) : Efficient O D xs b := by
  refine ⟨hb.1,hb.2,?_⟩
  intro x hx hf hd
  apply ha.undominated x hx hf
  simpa only [he] using hd

theorem no_feasible_no_front (O : CostOrder C) (D : CandidateContext A C)
    (xs : List A) (h : ∀ a, ¬ Listed D xs a) : ∀ a, ¬ Efficient O D xs a :=
  fun a ha => h a ⟨ha.mem,ha.feasible⟩
end Front
end ParetoGeometry
