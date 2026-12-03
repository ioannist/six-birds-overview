import LadderCompose.ClosureRelation

namespace LadderCompose

universe u v w x

/-- A reached fine lens refines a reached coarse lens when a declared collapse
map makes the carrier maps commute.  The collapse is stored as data because it
is also the adapter needed by later package comparisons. -/
structure LensRefinement
    {Z : Type u} {Xf : Type v} {Xc : Type w}
    (fine : ReachedLens Z Xf) (coarse : ReachedLens Z Xc) where
  collapse : Xf → Xc
  commutes : ∀ z, collapse (fine.map z) = coarse.map z

namespace LensRefinement

/-- Equality at the fine lens implies equality at the coarse lens. -/
theorem coarse_equal_of_fine_equal
    {Z : Type u} {Xf : Type v} {Xc : Type w}
    {fine : ReachedLens Z Xf} {coarse : ReachedLens Z Xc}
    (R : LensRefinement fine coarse)
    {z z' : Z} (h : fine.map z = fine.map z') :
    coarse.map z = coarse.map z' := by
  rw [← R.commutes z, ← R.commutes z', h]

/-- A downstream kernel constant on coarse fibers is automatically constant on
all finer fibers.  This is the exact monotone core that survives even though
actual fixed-route mismatch can move in either direction. -/
theorem fiberConstant_monotone
    {Z : Type u} {Xf : Type v} {Xc : Type w} {Y : Type x}
    {fine : ReachedLens Z Xf} {coarse : ReachedLens Z Xc}
    (R : LensRefinement fine coarse)
    (K : Kernel Z Y)
    (h : FiberConstant coarse K) : FiberConstant fine K := by
  intro z z' hzz
  exact h z z' (R.coarse_equal_of_fine_equal hzz)

/-- Every coarse-fiber pair bound remains valid after refinement because the
fine pair set is a subset of the coarse pair set. -/
theorem fiberDiameterBound_monotone
    {Z : Type u} {Xf : Type v} {Xc : Type w} {Y : Type x}
    [Fintype Y]
    {fine : ReachedLens Z Xf} {coarse : ReachedLens Z Xc}
    (R : LensRefinement fine coarse)
    (K : Kernel Z Y) (c : Rat)
    (h : FiberDiameterBound coarse K c) : FiberDiameterBound fine K c := by
  intro z z' hzz
  exact h z z' (R.coarse_equal_of_fine_equal hzz)

end LensRefinement

/-- Abstract theorem-family name for the monotone part of DLC-T8: relative
lumpability bounds cannot worsen when only the intermediate partition is
refined and the downstream top readout is held fixed. -/
theorem DLC_T8A_relative_lumpability_refinement_monotone
    {Z : Type u} {Xf : Type v} {Xc : Type w} {Y : Type x}
    [Fintype Y]
    {fine : ReachedLens Z Xf} {coarse : ReachedLens Z Xc}
    (R : LensRefinement fine coarse)
    (K : Kernel Z Y) (c : Rat)
    (h : FiberDiameterBound coarse K c) : FiberDiameterBound fine K c :=
  R.fiberDiameterBound_monotone K c h

/-- Exact universal composability is stable under intermediate refinement. -/
theorem DLC_T8B_universal_composability_survives_refinement
    {Z : Type u} {Xf : Type v} {Xc : Type w} {Y : Type x}
    {fine : ReachedLens Z Xf} {coarse : ReachedLens Z Xc}
    (R : LensRefinement fine coarse)
    (K : Kernel Z Y)
    (h : FiberConstant coarse K) : FiberConstant fine K :=
  R.fiberConstant_monotone K h


/-- Route difference at a declared reconstruction projection and common top
readout.  This carrier-level form lets two intermediate lens types be compared
without identifying their macro carriers. -/
def routeDifferenceAtProjection [Fintype Z] [DecidableEq Z]
    (A B : StochasticKernel Z Z) (Pi : Kernel Z Z) (Qh : Kernel Z Y) :
    Kernel Z Y :=
  kernelComp (kernelComp (kernelComp A.val
    (subKernel Pi (identityKernel : Kernel Z Z))) B.val) Qh

/-- Exact change in route defect caused by replacing one intermediate
projection by another. -/
def intermediateProjectionChange [Fintype Z]
    (A B : StochasticKernel Z Z) (PiFine PiCoarse : Kernel Z Z)
    (Qh : Kernel Z Y) : Kernel Z Y :=
  kernelComp (kernelComp (kernelComp A.val
    (subKernel PiFine PiCoarse)) B.val) Qh

/-- The difference between fine- and coarse-intermediate route defects is
exactly `A (PiFine-PiCoarse) B Qh`.  No monotonicity of its norm follows. -/
theorem routeDifference_refinement_change_closed_form
    [Fintype Z] [DecidableEq Z]
    (A B : StochasticKernel Z Z) (PiFine PiCoarse : Kernel Z Z)
    (Qh : Kernel Z Y) :
    subKernel (routeDifferenceAtProjection A B PiFine Qh)
      (routeDifferenceAtProjection A B PiCoarse Qh) =
      intermediateProjectionChange A B PiFine PiCoarse Qh := by
  classical
  funext z y
  simp [routeDifferenceAtProjection, intermediateProjectionChange,
    kernelComp, subKernel, Finset.sum_sub_distrib, mul_sub, sub_mul]

/-- DLC-T8 refinement core: the universal pair-diameter certificate is
monotone under refinement, while the fixed-route change has an exact signed
normal form whose norm can move in either direction (the latter is witnessed
by LCM-17 and LCM-18). -/
theorem DLC_T8_refinement_core
    {Z : Type u} {Xf : Type v} {Xc : Type w} {Y : Type x}
    [Fintype Z] [Fintype Y] [DecidableEq Z]
    {fine : ReachedLens Z Xf} {coarse : ReachedLens Z Xc}
    (R : LensRefinement fine coarse)
    (K : Kernel Z Y) (c : Rat)
    (h : FiberDiameterBound coarse K c)
    (A B : StochasticKernel Z Z) (PiFine PiCoarse : Kernel Z Z)
    (Qh : Kernel Z Y) :
    FiberDiameterBound fine K c ∧
    subKernel (routeDifferenceAtProjection A B PiFine Qh)
      (routeDifferenceAtProjection A B PiCoarse Qh) =
      intermediateProjectionChange A B PiFine PiCoarse Qh :=
  ⟨R.fiberDiameterBound_monotone K c h,
   routeDifference_refinement_change_closed_form A B PiFine PiCoarse Qh⟩

end LadderCompose

namespace LadderCompose

universe u v w

/-- Exact change kernel when only the intermediate reconstruction projection
is changed. -/
def projectionRefinementChange [Fintype Z]
    (A : Kernel α Z) (PiFine PiCoarse B : Kernel Z Z)
    (Qh : Kernel Z Y) : Kernel α Y :=
  kernelComp (kernelComp (kernelComp A (subKernel PiFine PiCoarse)) B) Qh

/-- Difference of the two fixed-route defects equals the propagated
projection change. -/
theorem routeDifference_refinement_change
    [Fintype Z] [DecidableEq Z]
    (A : Kernel α Z) (PiFine PiCoarse B : Kernel Z Z)
    (Qh : Kernel Z Y) :
    subKernel
      (kernelComp (kernelComp (kernelComp A
        (subKernel PiFine identityKernel)) B) Qh)
      (kernelComp (kernelComp (kernelComp A
        (subKernel PiCoarse identityKernel)) B) Qh) =
      projectionRefinementChange A PiFine PiCoarse B Qh := by
  classical
  funext a y
  simp [projectionRefinementChange, subKernel, kernelComp,
    Finset.sum_sub_distrib, sub_mul, mul_sub]

/-- Alias fixing the Phase-5 theorem-family name for the refinement-monotone
universal core. -/
theorem DLC_T8B_relative_lumpability_refinement_monotone
    {Z : Type u} {Xf : Type v} {Xc : Type w} {Y : Type*}
    [Fintype Y]
    {fine : ReachedLens Z Xf} {coarse : ReachedLens Z Xc}
    (R : LensRefinement fine coarse)
    (K : Kernel Z Y) (c : Rat)
    (h : FiberDiameterBound coarse K c) : FiberDiameterBound fine K c :=
  R.fiberDiameterBound_monotone K c h

/-- DLC-T8B also records the exact algebraic change identity.  Actual RM is a
maximum norm of the two defects and can move in either direction, as LCM-17
and LCM-18 prove. -/
theorem DLC_T8B_fixed_route_refinement_change
    [Fintype Z] [DecidableEq Z]
    (A : Kernel α Z) (PiFine PiCoarse B : Kernel Z Z)
    (Qh : Kernel Z Y) :
    subKernel
      (kernelComp (kernelComp (kernelComp A
        (subKernel PiFine identityKernel)) B) Qh)
      (kernelComp (kernelComp (kernelComp A
        (subKernel PiCoarse identityKernel)) B) Qh) =
      projectionRefinementChange A PiFine PiCoarse B Qh :=
  routeDifference_refinement_change A PiFine PiCoarse B Qh

end LadderCompose
