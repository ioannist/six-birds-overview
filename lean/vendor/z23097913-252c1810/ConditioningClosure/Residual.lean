import ConditioningClosure.KernelDistance

namespace ConditioningClosure

open LadderCompose

universe u

variable {α : Type u} [Fintype α]

/-- Exact fixed-point residual in total variation. -/
def residual (μ : ProbabilityRow α) (E : StochasticKernel α α) : Rat :=
  rowDistance μ.val (rowMul μ.val E.val)

/-- Approximate fixed-point predicate. -/
def ApproxFixed (E : StochasticKernel α α) (μ : ProbabilityRow α) (η : Rat) : Prop :=
  residual μ E ≤ η

/-- Exact fixed-point predicate. -/
def ExactFixed (E : StochasticKernel α α) (μ : ProbabilityRow α) : Prop :=
  rowMul μ.val E.val = μ.val

/-- Finite exact fixedness is decidable by evaluation. -/
instance exactFixedDecidable [DecidableEq α]
    (E : StochasticKernel α α) (μ : ProbabilityRow α) :
    Decidable (ExactFixed E μ) := by
  unfold ExactFixed
  infer_instance

/-- A finite row's nonnegativity is decidable by evaluation.  The canonical
Project-4 predicate deliberately carries no decision instance itself. -/
instance nonnegativeRowDecidable [DecidableEq α] (r : Row α) :
    Decidable (NonnegativeRow r) := by
  unfold NonnegativeRow
  infer_instance

/-- Finite residual sublevel membership is decidable by evaluation. -/
instance approxFixedDecidable
    (E : StochasticKernel α α) (μ : ProbabilityRow α) (η : Rat) :
    Decidable (ApproxFixed E μ η) := by
  unfold ApproxFixed
  infer_instance

/-- Residuals are nonnegative. -/
theorem residual_nonnegative (μ : ProbabilityRow α) (E : StochasticKernel α α) :
    0 ≤ residual μ E :=
  rowDistance_nonnegative _ _

/-- Exact fixed points have zero residual. -/
theorem residual_eq_zero_of_exactFixed
    (E : StochasticKernel α α) (μ : ProbabilityRow α)
    (h : ExactFixed E μ) : residual μ E = 0 := by
  unfold residual ExactFixed at *
  rw [h]
  exact rowDistance_self _

/-- Exact fixed points are approximate at every nonnegative tolerance. -/
theorem approxFixed_of_exactFixed
    (E : StochasticKernel α α) (μ : ProbabilityRow α) (η : Rat)
    (hη : 0 ≤ η) (h : ExactFixed E μ) : ApproxFixed E μ η := by
  unfold ApproxFixed
  rw [residual_eq_zero_of_exactFixed E μ h]
  exact hη

end ConditioningClosure
