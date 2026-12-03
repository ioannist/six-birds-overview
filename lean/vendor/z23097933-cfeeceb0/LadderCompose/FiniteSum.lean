import LadderCompose.Basic

open scoped BigOperators

namespace LadderCompose

universe u v w x

/-- Total signed mass of a finite row. -/
def rowMass [Fintype α] (r : Row α) : Rat :=
  ∑ a, r a

/-- Right action of a kernel on a row. -/
def rowMul [Fintype α] (r : Row α) (K : Kernel α β) : Row β :=
  fun b => ∑ a, r a * K a b

/-- Execution-order composition: first `K`, then `L`. -/
def kernelComp [Fintype β] (K : Kernel α β) (L : Kernel β γ) : Kernel α γ :=
  fun a c => ∑ b, K a b * L b c

@[simp] theorem rowMul_apply [Fintype α] (r : Row α) (K : Kernel α β) (b : β) :
    rowMul r K b = ∑ a, r a * K a b := rfl

@[simp] theorem kernelComp_apply [Fintype β] (K : Kernel α β) (L : Kernel β γ)
    (a : α) (c : γ) :
    kernelComp K L a c = ∑ b, K a b * L b c := rfl

/-- Finite kernel action is associative. -/
theorem rowMul_kernelComp [Fintype α] [Fintype β]
    (r : Row α) (K : Kernel α β) (L : Kernel β γ) :
    rowMul (rowMul r K) L = rowMul r (kernelComp K L) := by
  classical
  funext c
  simp only [rowMul, kernelComp, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

/-- Finite kernel composition is associative. -/
theorem kernelComp_assoc [Fintype β] [Fintype γ]
    (K : Kernel α β) (L : Kernel β γ) (M : Kernel γ δ) :
    kernelComp (kernelComp K L) M = kernelComp K (kernelComp L M) := by
  funext a
  exact rowMul_kernelComp (K a) L M

@[simp] theorem rowMul_identity [Fintype α] [DecidableEq α] (r : Row α) :
    rowMul r (identityKernel : Kernel α α) = r := by
  classical
  funext a
  simp [rowMul, identityKernel]

@[simp] theorem identity_kernelComp [Fintype α] [DecidableEq α]
    (K : Kernel α β) :
    kernelComp (identityKernel : Kernel α α) K = K := by
  classical
  funext a b
  simp [kernelComp, identityKernel]

@[simp] theorem kernelComp_identity [Fintype β] [DecidableEq β]
    (K : Kernel α β) :
    kernelComp K (identityKernel : Kernel β β) = K := by
  funext a
  exact rowMul_identity (K a)

/-- Kernel composition is linear in its left input. -/
theorem kernelComp_left_sub [Fintype β]
    (K L : Kernel α β) (M : Kernel β γ) :
    kernelComp (subKernel K L) M =
      subKernel (kernelComp K M) (kernelComp L M) := by
  classical
  funext a c
  simp [kernelComp, subKernel, sub_mul, Finset.sum_sub_distrib]

/-- Kernel composition is linear in its right input. -/
theorem kernelComp_right_sub [Fintype β]
    (K : Kernel α β) (L M : Kernel β γ) :
    kernelComp K (subKernel L M) =
      subKernel (kernelComp K L) (kernelComp K M) := by
  classical
  funext a c
  simp [kernelComp, subKernel, mul_sub, Finset.sum_sub_distrib]

/-- Row action is linear over addition. -/
theorem rowMul_addRow [Fintype α]
    (r s : Row α) (K : Kernel α β) :
    rowMul (addRow r s) K = addRow (rowMul r K) (rowMul s K) := by
  classical
  funext b
  simp [rowMul, addRow, add_mul, Finset.sum_add_distrib]

/-- Row action is linear over subtraction. -/
theorem rowMul_subRow [Fintype α]
    (r s : Row α) (K : Kernel α β) :
    rowMul (subRow r s) K = subRow (rowMul r K) (rowMul s K) := by
  classical
  funext b
  simp [rowMul, subRow, sub_mul, Finset.sum_sub_distrib]

/-- Row action commutes with rational scaling. -/
theorem rowMul_scale [Fintype α]
    (c : Rat) (r : Row α) (K : Kernel α β) :
    rowMul (scaleRow c r) K = scaleRow c (rowMul r K) := by
  classical
  funext b
  simp [rowMul, scaleRow, Finset.mul_sum, mul_assoc]

/-- A Dirac row selects one kernel row. -/
@[simp] theorem rowMul_dirac [Fintype α] [DecidableEq α]
    (a : α) (K : Kernel α β) :
    rowMul (dirac a) K = K a := by
  classical
  funext b
  simp [rowMul, dirac]

@[simp] theorem subKernel_self (K : Kernel α β) :
    subKernel K K = zeroKernel α β := by
  funext a b
  simp [subKernel, zeroKernel]

@[simp] theorem kernelComp_zero_right [Fintype β]
    (K : Kernel α β) :
    kernelComp K (zeroKernel β γ) = zeroKernel α γ := by
  classical
  funext a c
  simp [kernelComp, zeroKernel]

@[simp] theorem zero_kernelComp [Fintype β]
    (K : Kernel β γ) :
    kernelComp (zeroKernel α β) K = zeroKernel α γ := by
  classical
  funext a c
  simp [kernelComp, zeroKernel]

end LadderCompose
