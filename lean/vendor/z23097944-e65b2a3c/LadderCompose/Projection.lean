import LadderCompose.Lift

namespace LadderCompose

universe u v

/-- Micro-level reconstruction projection `Q_f U_f`. -/
def reconstructionProjection [Fintype Z] [Fintype X] [DecidableEq X]
    (f : ReachedLens Z X) (U : BlockLift Z X f) : Kernel Z Z :=
  kernelComp f.qKernel U.weight

namespace reconstructionProjection

/-- `Π_f² = Π_f`. -/
theorem idempotent [Fintype X] [Fintype Z] [DecidableEq X]
    (f : ReachedLens Z X) (U : BlockLift Z X f) :
    kernelComp (reconstructionProjection f U) (reconstructionProjection f U) =
      reconstructionProjection f U := by
  calc
    kernelComp (kernelComp f.qKernel U.weight) (kernelComp f.qKernel U.weight)
        = kernelComp f.qKernel
            (kernelComp (kernelComp U.weight f.qKernel) U.weight) := by
              simp only [kernelComp_assoc]
    _ = kernelComp f.qKernel U.weight := by simp [U.section]

/-- Reconstruction preserves the exact lens readout: `Π_f Q_f = Q_f`. -/
theorem preserves_readout [Fintype X] [Fintype Z] [DecidableEq X]
    (f : ReachedLens Z X) (U : BlockLift Z X f) :
    kernelComp (reconstructionProjection f U) f.qKernel = f.qKernel := by
  calc
    kernelComp (kernelComp f.qKernel U.weight) f.qKernel
        = kernelComp f.qKernel (kernelComp U.weight f.qKernel) :=
          kernelComp_assoc f.qKernel U.weight f.qKernel
    _ = kernelComp f.qKernel identityKernel := by rw [U.section]
    _ = f.qKernel := kernelComp_identity f.qKernel

end reconstructionProjection

end LadderCompose
