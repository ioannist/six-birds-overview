import LadderCompose.Probability

open scoped BigOperators

namespace LadderCompose

/-- Exact finite row-stochastic kernel. -/
def IsStochastic [Fintype β] (K : Kernel α β) : Prop :=
  ∀ a, IsProbability (K a)

structure StochasticKernel (α : Type u) (β : Type v) [Fintype β] where
  val : Kernel α β
  nonnegative : ∀ a b, 0 ≤ val a b
  row_mass_one : ∀ a, rowMass (val a) = 1

namespace StochasticKernel

variable {α : Type u} {β : Type v} [Fintype β]

instance : CoeFun (StochasticKernel α β) (fun _ => α → β → Rat) := ⟨fun K => K.val⟩

@[simp] theorem isStochastic (K : StochasticKernel α β) : IsStochastic K.val := by
  intro a
  exact ⟨K.nonnegative a, K.row_mass_one a⟩

/-- A stochastic kernel preserves row mass. -/
theorem rowMass_rowMul [Fintype α] [Fintype β]
    (r : Row α) (K : StochasticKernel α β) :
    rowMass (rowMul r K.val) = rowMass r := by
  classical
  calc
    rowMass (rowMul r K.val)
        = ∑ b, ∑ a, r a * K.val a b := rfl
    _ = ∑ a, ∑ b, r a * K.val a b := Finset.sum_comm
    _ = ∑ a, r a * (∑ b, K.val a b) := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.mul_sum]
    _ = ∑ a, r a := by
      have h : ∀ a, (∑ b, K.val a b) = 1 := fun a => K.row_mass_one a
      simp [h]
    _ = rowMass r := rfl

/-- Stochastic kernels compose. -/
def comp [Fintype β] [Fintype γ]
    (K : StochasticKernel α β) (L : StochasticKernel β γ) :
    StochasticKernel α γ where
  val := kernelComp K.val L.val
  nonnegative := by
    intro a c
    exact Finset.sum_nonneg (fun b _ => mul_nonneg (K.nonnegative a b) (L.nonnegative b c))
  row_mass_one := by
    intro a
    simpa [kernelComp, K.row_mass_one] using rowMass_rowMul (K.val a) L

@[simp] theorem comp_val [Fintype β] [Fintype γ]
    (K : StochasticKernel α β) (L : StochasticKernel β γ) :
    (comp K L).val = kernelComp K.val L.val := rfl

end StochasticKernel

end LadderCompose

namespace LadderCompose
namespace StochasticKernel

variable {α : Type u} [Fintype α] [DecidableEq α]

/-- Exact identity stochastic kernel, used to expose the base route defect in
universal-composability arguments. -/
def identity : StochasticKernel α α where
  val := identityKernel
  nonnegative := by
    intro a b
    unfold identityKernel
    split <;> norm_num
  row_mass_one := by
    intro a
    simp [rowMass, identityKernel]

@[simp] theorem identity_val :
    (identity : StochasticKernel α α).val = identityKernel := rfl

end StochasticKernel
end LadderCompose
