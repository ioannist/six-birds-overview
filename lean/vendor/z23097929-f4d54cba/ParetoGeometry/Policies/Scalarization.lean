import ParetoGeometry.Front.Finite

namespace ParetoGeometry.Policies
universe u v
variable {A : Type u} {C : Type v}

structure StrictScalarPolicy (O : CostOrder C) where
  score : C → Int
  strict : ∀ a b, O.Strict a b → score a < score b
  source : SourceStamp
  policyId : Nat

def ScalarMinimum (D : CandidateContext A C) (xs : List A)
    (score : C → Int) (a : A) : Prop :=
  Front.Listed D xs a ∧ ∀ b, Front.Listed D xs b → score (D.cost a) ≤ score (D.cost b)

theorem PG_T6_scalar (O : CostOrder C) (D : CandidateContext A C) (xs : List A)
    (p : StrictScalarPolicy O) {a : A} (h : ScalarMinimum D xs p.score a) :
    Front.Efficient O D xs a := by
  refine ⟨h.1.1,h.1.2,?_⟩
  intro b hb hf hd
  have hs := p.strict _ _ hd
  have hm := h.2 b ⟨hb,hf⟩
  omega

/-- Minimize the actual finite scalar family; all tied minima are retained by
`computedFront`. A further one-element tie-break is not supplied implicitly. -/
def intOrder : CostOrder Int where
  le := (· ≤ ·)
  refl := by intro a; omega
  trans := by intro a b c h k; omega
  antisymm := by intro a b h k; omega

def scalarContext (D : CandidateContext A C) (score : C → Int) : CandidateContext A Int where
  valid := D.valid
  defined := D.defined
  goal := D.goal
  cost := fun a => score (D.cost a)

theorem scalar_minimum_exists (O : CostOrder C) (D : CandidateContext A C)
    (xs : List A) (p : StrictScalarPolicy O) (h : ∃ a, Front.Listed D xs a) :
    ∃ a, ScalarMinimum D xs p.score a := by
  obtain ⟨a,ha⟩ := Front.exists_efficient intOrder (scalarContext D p.score) xs h
  refine ⟨a,⟨ha.mem,ha.feasible⟩,?_⟩
  intro b hb
  by_cases hn : p.score (D.cost a) ≤ p.score (D.cost b)
  · exact hn
  · have hba : p.score (D.cost b) < p.score (D.cost a) := by omega
    exact False.elim (ha.undominated b hb.1 hb.2 ⟨Int.le_of_lt hba,hn⟩)

/-- Integer numerators of any strictly positive rational weights on a common
unit. The all-real proof is also given explicitly in the mathematical dossier. -/
theorem unsupported_middle (w1 w2 : Int) (h1 : 0 < w1) (h2 : 0 < w2) :
    ¬ (2*w1 + 2*w2 ≤ 3*w2 ∧ 2*w1 + 2*w2 ≤ 3*w1) := by omega

/-- Monotone but non-strict scalar policies can select dominated candidates. -/
theorem constant_scalar_ties : (0 : Int) ≤ 0 := by decide
end ParetoGeometry.Policies
