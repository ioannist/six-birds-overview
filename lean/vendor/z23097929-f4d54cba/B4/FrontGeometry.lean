import B4.CostGeometry
import ParetoGeometry.Front.Completeness
import ParetoGeometry.Policies.Scalarization

/-! P13 finite fronts, instantiated without identifying candidate equality and
cost equality. Mathematical catalog scope is independent of its serialization. -/
namespace B4.Fronts
open ParetoGeometry
universe u
variable {A : Type u}

instance : DecidableRel Charge.algebra.le := fun a b => Charge.le_decidable a b

def context (valid defined goal : A → Prop) (cost : A → Charge) : CandidateContext A Charge :=
  ⟨valid,defined,goal,cost⟩

abbrev CandidateFront (D : CandidateContext A Charge) (xs : List A) :=
  Front.CandidateFront Charge.algebra.toCostOrder D xs
abbrev ValueFront (D : CandidateContext A Charge) (xs : List A) :=
  Front.ValueFront Charge.algebra.toCostOrder D xs
abbrev Budget (D : CandidateContext A Charge) (xs : List A) :=
  Front.Budgets Charge.algebra.toCostOrder D xs

def normalize (D : CandidateContext A Charge) [DecidablePred D.Feasible] (xs : List A) : List A :=
  Front.computedFront Charge.algebra.toCostOrder D xs

theorem B4_T3_normalize (D : CandidateContext A Charge) [DecidablePred D.Feasible]
    (xs : List A) (a : A) : a ∈ normalize D xs ↔ Front.Efficient Charge.algebra.toCostOrder D xs a :=
  Front.computedFront_spec _ _ _ _

theorem B4_T3_budget (D : CandidateContext A Charge) [DecidablePred D.Feasible]
    (xs : List A) (b : Charge) : Budget D (normalize D xs) b ↔ Budget D xs b :=
  Front.computedFront_preserves_budgets _ _ _ _

/-- Every feasible supplied path has an ACTUAL retained path no more expensive. -/
def witnessBelow (D : CandidateContext A Charge) [DecidablePred D.Feasible]
    (xs : List A) (a : A) (ha : Front.Listed D xs a) :
    {m : A // Front.Efficient Charge.algebra.toCostOrder D xs m ∧ Charge.LE (D.cost m) (D.cost a)} :=
  Front.dominatingMinimum _ _ _ _ ha

theorem empty_no_budget (D : CandidateContext A Charge) (b : Charge) : ¬ Budget D [] b :=
  Front.budget_empty _ _ _

theorem equal_cost_retains (D : CandidateContext A Charge) (xs : List A) {a b : A}
    (ha : Front.Efficient Charge.algebra.toCostOrder D xs a) (hb : Front.Listed D xs b)
    (he : D.cost b=D.cost a) : Front.Efficient Charge.algebra.toCostOrder D xs b :=
  Front.equal_cost_retains_candidate _ _ ha hb he

theorem distinct_values_incomparable (D : CandidateContext A Charge) (xs : List A) {a b : A}
    (ha : Front.Efficient Charge.algebra.toCostOrder D xs a)
    (hb : Front.Efficient Charge.algebra.toCostOrder D xs b) (h : D.cost a ≠ D.cost b) :
    ¬ Charge.LE (D.cost a) (D.cost b) ∧ ¬ Charge.LE (D.cost b) (D.cost a) :=
  Front.efficient_distinct_values_incomparable _ _ ha hb h

/-- Keep numerical values distinct without relying on a path BEq instance. -/
def uniqueValues : List Charge → List Charge
  | [] => []
  | c::cs => if c ∈ cs then uniqueValues cs else c::uniqueValues cs

theorem uniqueValues_mem (xs : List Charge) (c : Charge) : c ∈ uniqueValues xs ↔ c ∈ xs := by
  induction xs with
  | nil => simp [uniqueValues]
  | cons a xs ih =>
    by_cases ha : a ∈ xs
    · simp only [uniqueValues,ha,if_pos,ih,List.mem_cons]
      constructor
      · exact Or.inr
      · rintro (rfl | h); exact ha; exact h
    · rw [uniqueValues, if_neg ha]
      simp only [List.mem_cons, ih]

theorem uniqueValues_nodup (xs : List Charge) : (uniqueValues xs).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a xs ih =>
    by_cases ha : a ∈ xs
    · simpa only [uniqueValues,ha,if_pos] using ih
    · rw [uniqueValues, if_neg ha]
      exact List.nodup_cons.mpr ⟨fun h => ha ((uniqueValues_mem xs a).1 h), ih⟩

/-- Values never replace the retained candidate list. -/
def values (D : CandidateContext A Charge) [DecidablePred D.Feasible] (xs : List A) : List Charge :=
  uniqueValues ((normalize D xs).map D.cost)

theorem values_spec (D : CandidateContext A Charge) [DecidablePred D.Feasible]
    (xs : List A) (c : Charge) : c ∈ values D xs ↔ ValueFront D xs c := by
  rw [values,uniqueValues_mem,List.mem_map]
  constructor
  · rintro ⟨a,ha,hc⟩; exact ⟨a,(B4_T3_normalize D xs a).1 ha,hc⟩
  · rintro ⟨a,ha,hc⟩; exact ⟨a,(B4_T3_normalize D xs a).2 ha,hc⟩

theorem idempotent_membership (D : CandidateContext A Charge) [DecidablePred D.Feasible]
    (xs : List A) (a : A) : a ∈ normalize D (normalize D xs) ↔ a ∈ normalize D xs :=
  Front.computedFront_idempotent_membership _ _ _ _

/-- Coverage is only for the specified validity class, not every possible route. -/
theorem covered_front (D : CandidateContext A Charge) (xs : List A)
    (full : CatalogCoverage D.valid xs) (a : A) :
    Front.Efficient Charge.algebra.toCostOrder D xs a ↔
      Front.SemanticEfficient Charge.algebra.toCostOrder D a :=
  Front.PG_T0_complete _ _ _ full a

theorem covered_budgets (D : CandidateContext A Charge) (xs : List A)
    (full : CatalogCoverage D.valid xs) (b : Charge) :
    Budget D xs b ↔ Front.SemanticBudgets Charge.algebra.toCostOrder D b :=
  Front.covered_budget_iff_semantic _ _ _ full b

theorem missing_candidate (D : CandidateContext A Charge) (xs : List A)
    (a : A) (hv : D.valid a) (hm : a ∉ xs) : ¬ CatalogCoverage D.valid xs :=
  Front.omitted_valid_refutes_coverage D xs a hv hm

/-- This logical form permits semantic success at a goal on the empty path. -/
theorem identity_budget {S : Type u} {E : S → S → Type} (s : S)
    (goal : S → Prop) (hg : goal s) (cost : (Σ t, ParetoGeometry.Path E s t) → Charge)
    (hc : cost ⟨s,.nil s⟩ = {}) (b : Charge) :
    ∃ p : Σ t, ParetoGeometry.Path E s t, goal p.1 ∧ Charge.LE (cost p) b := by
  exact ⟨⟨s,.nil s⟩,hg,by simpa only [hc] using Charge.nonnegative b⟩

/-- Inherited scalar policy implication; it is not the converse. -/
theorem scalar_minimum_efficient (D : CandidateContext A Charge) (xs : List A)
    (p : Policies.StrictScalarPolicy Charge.algebra.toCostOrder) {a : A}
    (h : Policies.ScalarMinimum D xs p.score a) : Front.Efficient Charge.algebra.toCostOrder D xs a :=
  Policies.PG_T6_scalar _ _ _ p h

theorem unsupported_middle (w1 w2 : Int) (h1 : 0<w1) (h2 : 0<w2) :
    ¬ (2*w1+2*w2≤3*w2 ∧ 2*w1+2*w2≤3*w1) := Policies.unsupported_middle w1 w2 h1 h2

end B4.Fronts
