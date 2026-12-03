import LadderCompose.Lens
import LadderCompose.TotalVariation

namespace LadderCompose

universe u v w

/-- A proof-carrying exact block lift. The `section` field is mathematically
redundant under stochasticity and block support, but is retained explicitly in
this Mathlib-backed finite core so downstream composition theorems have a small trusted
interface. Exact evaluators separately verify the redundancy. -/
structure BlockLift (Z : Type u) (X : Type v)
    [Fintype Z] [Fintype X] [DecidableEq X] (f : ReachedLens Z X) where
  kernel : StochasticKernel X Z
  supported : ∀ x z, kernel.val x z ≠ 0 → f.map z = x
  «section» : kernelComp kernel.val f.qKernel = identityKernel

namespace BlockLift

variable {Z : Type u} {X : Type v} [Fintype Z] [Fintype X] [DecidableEq X]
variable {f : ReachedLens Z X}

abbrev weight (U : BlockLift Z X f) : Kernel X Z := U.kernel.val

@[simp] theorem section_apply (U : BlockLift Z X f) :
    kernelComp U.weight f.qKernel = identityKernel := U.section

/-- Reconstruction of an exact signed macro row. -/
def reconstruct [Fintype X] (U : BlockLift Z X f) (r : Row X) : Row Z :=
  rowMul r U.weight

/-- A block lift is an exact TV isometry. The upper inequality is stochastic
contraction. The lower inequality follows by pushing the reconstruction back
through the deterministic lens and using the section law. -/
theorem tv_isometry [Fintype Z] [Fintype X] [DecidableEq X]
    (U : BlockLift Z X f) (r : Row X) :
    tv (reconstruct U r) = tv r := by
  apply le_antisymm
  · exact tv_stochastic_right_contraction r U.kernel
  · have h := tv_stochastic_right_contraction (reconstruct U r) f.stochasticKernel
    have hk : rowMul (reconstruct U r) f.stochasticKernel.val = r := by
      show rowMul (rowMul r U.weight) f.qKernel = r
      rw [rowMul_kernelComp, U.section, rowMul_identity]
    rw [hk] at h
    exact h

end BlockLift

end LadderCompose

namespace LadderCompose

/-- If a label is not reached, every row supported in its empty fiber has mass
zero. This is the formal reason the project works on reached carriers. -/
theorem supported_row_mass_zero_of_unreached [Fintype Z]
    (f : Z → X) (x : X) (hunreached : ∀ z, f z ≠ x)
    (u : Row Z) (hsupp : ∀ z, u z ≠ 0 → f z = x) :
    rowMass u = 0 := by
  have hz : ∀ z, u z = 0 := by
    intro z
    by_contra h
    exact hunreached z (hsupp z h)
  simp [rowMass, hz]

end LadderCompose
