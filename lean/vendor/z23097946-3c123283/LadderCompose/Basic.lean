import Mathlib

open scoped BigOperators

namespace LadderCompose

universe u v w x

/-- Exact finite signed rows. Distributions act on kernels from the left. -/
abbrev Row (α : Type u) := α → Rat

/-- Exact finite kernels in row-vector convention. -/
abbrev Kernel (α : Type u) (β : Type v) := α → β → Rat

/-- Pointwise zero row. -/
def zeroRow (α : Type u) : Row α := fun _ => 0

/-- Pointwise row addition. -/
def addRow (r s : Row α) : Row α := fun a => r a + s a

/-- Pointwise row subtraction. -/
def subRow (r s : Row α) : Row α := fun a => r a - s a

/-- Scalar multiplication of a row. -/
def scaleRow (c : Rat) (r : Row α) : Row α := fun a => c * r a

/-- Pointwise zero kernel. -/
def zeroKernel (α : Type u) (β : Type v) : Kernel α β := fun _ _ => 0

/-- Pointwise kernel subtraction. -/
def subKernel (K L : Kernel α β) : Kernel α β :=
  fun a b => K a b - L a b

/-- The exact Dirac row. -/
def dirac [DecidableEq α] (a : α) : Row α :=
  fun b => if b = a then 1 else 0

/-- Identity kernel. -/
def identityKernel [DecidableEq α] : Kernel α α :=
  fun a b => if b = a then 1 else 0

inductive BuildStatus where
  | planned
  | mathProvedWrittenUncompiled
  | kernelVerified
  | refuted
  deriving Repr, DecidableEq

end LadderCompose
