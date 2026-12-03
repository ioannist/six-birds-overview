import LadderCompose.FiniteSum

open scoped BigOperators

namespace LadderCompose

/-- Pointwise nonnegativity. -/
def NonnegativeRow (r : Row α) : Prop := ∀ a, 0 ≤ r a

/-- Exact finite probability row. -/
def IsProbability [Fintype α] (r : Row α) : Prop :=
  NonnegativeRow r ∧ rowMass r = 1

structure ProbabilityRow (α : Type u) [Fintype α] where
  val : Row α
  nonnegative : NonnegativeRow val
  mass_one : rowMass val = 1

namespace ProbabilityRow

variable {α : Type u} [Fintype α]

instance : CoeFun (ProbabilityRow α) (fun _ => α → Rat) := ⟨fun p => p.val⟩

@[simp] theorem isProbability (p : ProbabilityRow α) : IsProbability p.val :=
  ⟨p.nonnegative, p.mass_one⟩

end ProbabilityRow

end LadderCompose
