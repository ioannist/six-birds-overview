import LadderCompose.PackInstantiation

namespace LadderCompose

universe u v w

/-- Route with one reconstruction projection inserted between two declared
stochastic segments. -/
def placedProjectionRoute [Fintype Z]
    (L : Kernel α Z) (Pi R : Kernel Z Z) (Qh : Kernel Z Y) : Kernel α Y :=
  kernelComp (kernelComp (kernelComp L Pi) R) Qh

/-- Same elapsed-time route with no intermediate reconstruction. -/
def directSegmentRoute [Fintype Z]
    (L : Kernel α Z) (R : Kernel Z Z) (Qh : Kernel Z Y) : Kernel α Y :=
  kernelComp (kernelComp L R) Qh

/-- Exact staged-minus-direct placement defect. -/
def projectionPlacementDifference [Fintype Z]
    (L : Kernel α Z) (Pi R : Kernel Z Z) (Qh : Kernel Z Y) : Kernel α Y :=
  subKernel (placedProjectionRoute L Pi R Qh)
    (directSegmentRoute L R Qh)

/-- The placement defect has the same closed form as the two-rung route defect:
`L (Pi-I) R Q_h`. -/
theorem projectionPlacementDifference_closed_form
    [Fintype Z] [DecidableEq Z]
    (L : Kernel α Z) (Pi R : Kernel Z Z) (Qh : Kernel Z Y) :
    projectionPlacementDifference L Pi R Qh =
      kernelComp (kernelComp (kernelComp L
        (subKernel Pi identityKernel)) R) Qh := by
  unfold projectionPlacementDifference placedProjectionRoute directSegmentRoute
  simp only [kernelComp_right_sub, kernelComp_left_sub, kernelComp_identity]

/-- A projection immediately before a readout it preserves is invisible. -/
theorem finalProjection_invisible
    [Fintype Z]
    (L : Kernel α Z) (Pi : Kernel Z Z) (Qh : Kernel Z Y)
    (h : kernelComp Pi Qh = Qh) :
    kernelComp (kernelComp L Pi) Qh = kernelComp L Qh := by
  rw [kernelComp_assoc, h]

/-- DLC-T8D: algebraically identical macro/projection routes share a zero set,
but moving the projection changes the route itself.  Exact countermodels are
LCM-25. -/
theorem DLC_T8D_projection_placement_normal_form
    [Fintype Z] [DecidableEq Z]
    (L : Kernel α Z) (Pi R : Kernel Z Z) (Qh : Kernel Z Y) :
    projectionPlacementDifference L Pi R Qh =
      kernelComp (kernelComp (kernelComp L
        (subKernel Pi identityKernel)) R) Qh :=
  projectionPlacementDifference_closed_form L Pi R Qh

end LadderCompose
