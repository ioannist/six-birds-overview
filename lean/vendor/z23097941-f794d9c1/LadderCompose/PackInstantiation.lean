import LadderCompose.Refinement

namespace LadderCompose

universe u v w

namespace ReachedTower

variable {Z : Type u} {X : Type v} {Y : Type w}
variable [Fintype Z] [Fintype X] [Fintype Y]
variable [DecidableEq Z] [DecidableEq X] [DecidableEq Y]

/-- The micro-source convention audits the route on every microstate. -/
abbrev microSourceDifference
    (T : ReachedTower Z X Y)
    (A B : StochasticKernel Z Z)
    (Uf : BlockLift Z X T.fine) : Kernel Z Y :=
  T.routeDifference A B Uf

/-- The fine-package-source convention audits only inputs reconstructed from
one fine macrostate.  Algebraically it is `U_f` followed by the micro-source
route difference. -/
def fineSourceDifference
    (T : ReachedTower Z X Y)
    (A B : StochasticKernel Z Z)
    (Uf : BlockLift Z X T.fine) : Kernel X Y :=
  kernelComp Uf.weight (T.routeDifference A B Uf)

/-- Re-reading a fine-source difference on the micro carrier gives the fine
projection of the original micro-source difference. -/
theorem qKernel_fineSourceDifference
    (T : ReachedTower Z X Y)
    (A B : StochasticKernel Z Z)
    (Uf : BlockLift Z X T.fine) :
    kernelComp T.fine.qKernel (T.fineSourceDifference A B Uf) =
      kernelComp (reconstructionProjection T.fine Uf)
        (T.routeDifference A B Uf) := by
  simp [fineSourceDifference, reconstructionProjection, kernelComp_assoc]

/-- Exactness on every micro input implies exactness on the smaller family of
prototype-supported fine-package inputs. -/
theorem fineSource_zero_of_microSource_zero
    (T : ReachedTower Z X Y)
    (A B : StochasticKernel Z Z)
    (Uf : BlockLift Z X T.fine)
    (h : T.routeDifference A B Uf = zeroKernel Z Y) :
    T.fineSourceDifference A B Uf = zeroKernel X Y := by
  rw [fineSourceDifference, h, kernelComp_zero_right]

/-- If the micro-source difference is itself reconstructible from the fine
source, then zero on fine-package inputs implies zero on every micro input. -/
theorem microSource_zero_of_fineSource_zero_of_projectionFixed
    (T : ReachedTower Z X Y)
    (A B : StochasticKernel Z Z)
    (Uf : BlockLift Z X T.fine)
    (hfix : kernelComp (reconstructionProjection T.fine Uf)
      (T.routeDifference A B Uf) = T.routeDifference A B Uf)
    (hzero : T.fineSourceDifference A B Uf = zeroKernel X Y) :
    T.routeDifference A B Uf = zeroKernel Z Y := by
  rw [← hfix, ← T.qKernel_fineSourceDifference A B Uf, hzero,
    kernelComp_zero_right]

/-- Under source reconstructibility, the micro-source and fine-source pack
instantiations have exactly the same zero set. -/
theorem microSource_zero_iff_fineSource_zero_of_projectionFixed
    (T : ReachedTower Z X Y)
    (A B : StochasticKernel Z Z)
    (Uf : BlockLift Z X T.fine)
    (hfix : kernelComp (reconstructionProjection T.fine Uf)
      (T.routeDifference A B Uf) = T.routeDifference A B Uf) :
    T.routeDifference A B Uf = zeroKernel Z Y ↔
      T.fineSourceDifference A B Uf = zeroKernel X Y := by
  constructor
  · exact T.fineSource_zero_of_microSource_zero A B Uf
  · exact T.microSource_zero_of_fineSource_zero_of_projectionFixed A B Uf hfix

/-- DLC-T8C: the literal macro route and projection route are identical
(Phase 2); micro-source exactness always descends to fine-source exactness;
and zero-set equivalence in the reverse direction requires the declared
source-reconstructibility gate. -/
theorem DLC_T8C_pack_instantiation_classification
    (T : ReachedTower Z X Y)
    (A B : StochasticKernel Z Z)
    (Uf : BlockLift Z X T.fine)
    (hfix : kernelComp (reconstructionProjection T.fine Uf)
      (T.routeDifference A B Uf) = T.routeDifference A B Uf) :
    T.sequentialRouteViaMacro A B Uf = T.sequentialRoute A B Uf ∧
    (T.routeDifference A B Uf = zeroKernel Z Y ↔
      T.fineSourceDifference A B Uf = zeroKernel X Y) :=
  ⟨T.sequentialRouteViaMacro_eq_sequentialRoute A B Uf,
   T.microSource_zero_iff_fineSource_zero_of_projectionFixed A B Uf hfix⟩


/-- A final fine reconstruction immediately followed by the composite readout
is observationally invisible. -/
theorem fineProjection_preserves_compositeReadout
    (T : ReachedTower Z X Y)
    (Uf : BlockLift Z X T.fine) :
    kernelComp (reconstructionProjection T.fine Uf) T.composite.qKernel =
      T.composite.qKernel := by
  calc
    kernelComp (reconstructionProjection T.fine Uf) T.composite.qKernel =
      kernelComp (reconstructionProjection T.fine Uf)
        (kernelComp T.fine.qKernel T.top.qKernel) := by
          rw [T.fine.qKernel_then T.top]
    _ = kernelComp
        (kernelComp (reconstructionProjection T.fine Uf) T.fine.qKernel)
        T.top.qKernel := by rw [kernelComp_assoc]
    _ = kernelComp T.fine.qKernel T.top.qKernel := by
          rw [reconstructionProjection.preserves_readout]
    _ = T.composite.qKernel := T.fine.qKernel_then T.top

/-- Variant staged route with one redundant final fine reconstruction. -/
def sequentialRouteWithFinalFineProjection
    (T : ReachedTower Z X Y)
    (A B : StochasticKernel Z Z)
    (Uf : BlockLift Z X T.fine) : Kernel Z Y :=
  kernelComp
    (kernelComp
      (kernelComp
        (kernelComp A.val (reconstructionProjection T.fine Uf)) B.val)
      (reconstructionProjection T.fine Uf))
    T.composite.qKernel

/-- The added final fine projection does not change the top readout. -/
theorem sequentialRouteWithFinalFineProjection_eq
    (T : ReachedTower Z X Y)
    (A B : StochasticKernel Z Z)
    (Uf : BlockLift Z X T.fine) :
    T.sequentialRouteWithFinalFineProjection A B Uf =
      T.sequentialRoute A B Uf := by
  simp [sequentialRouteWithFinalFineProjection, sequentialRoute,
    kernelComp_assoc, T.fineProjection_preserves_compositeReadout Uf]

/-- A final projection after all elapsed dynamics is always invisible at the
composite readout.  This is the exact endpoint of the projection-placement
family used by LCM-25. -/
theorem finalFineProjection_readout_invisible
    (T : ReachedTower Z X Y)
    (C : Kernel Z Z)
    (Uf : BlockLift Z X T.fine) :
    kernelComp (kernelComp C (reconstructionProjection T.fine Uf))
      T.composite.qKernel = kernelComp C T.composite.qKernel := by
  simp [kernelComp_assoc, T.fineProjection_preserves_compositeReadout Uf]

/-- Algebraically identical route presentations share their zero set, while
source-domain restriction needs the projection-fixed gate. -/
theorem DLC_T8D_algebraically_identical_pack_presentations
    (T : ReachedTower Z X Y)
    (A B : StochasticKernel Z Z)
    (Uf : BlockLift Z X T.fine) :
    T.sequentialRouteViaMacro A B Uf = T.sequentialRoute A B Uf ∧
    T.sequentialRouteWithFinalFineProjection A B Uf =
      T.sequentialRoute A B Uf :=
  ⟨T.sequentialRouteViaMacro_eq_sequentialRoute A B Uf,
   T.sequentialRouteWithFinalFineProjection_eq A B Uf⟩

end ReachedTower

end LadderCompose
