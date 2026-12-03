import LadderCompose.LiftCoherence

namespace LadderCompose

/-- Phase-1 normal form for a reached exact package. -/
structure ReachedPackage (Z : Type u) (X : Type v)
    [Fintype Z] [Fintype X] [DecidableEq X] where
  lens : ReachedLens Z X
  lift : BlockLift Z X lens

namespace ReachedPackage

variable {Z : Type u} {X : Type v} [Fintype Z] [Fintype X] [DecidableEq X]

abbrev readout (P : ReachedPackage Z X) : Kernel Z X := P.lens.qKernel
abbrev reconstruct (P : ReachedPackage Z X) : Kernel X Z := P.lift.weight
abbrev projection (P : ReachedPackage Z X) : Kernel Z Z :=
  reconstructionProjection P.lens P.lift

end ReachedPackage

end LadderCompose
