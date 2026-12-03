import LadderCompose.Packaging

namespace LadderCompose

universe u v w x

namespace ReachedTower

variable {Z : Type u} {X : Type v} {Y : Type w}
variable [Fintype Z] [Fintype X] [Fintype Y]
variable [DecidableEq Z] [DecidableEq X] [DecidableEq Y]

/-- Exact intermediate macro-kernel `U_f B Q_f`. -/
def inducedIntermediateKernel
    (T : ReachedTower Z X Y)
    (Uf : BlockLift Z X T.fine)
    (B : StochasticKernel Z Z) : StochasticKernel X X :=
  StochasticKernel.comp (StochasticKernel.comp Uf.kernel B) T.fine.stochasticKernel

/-- Direct two-segment readout route `A B Q_h`. -/
def directRoute
    (T : ReachedTower Z X Y)
    (A B : StochasticKernel Z Z) : Kernel Z Y :=
  kernelComp (kernelComp A.val B.val) T.composite.qKernel

/-- Literal staged route `A Q_f (U_f B Q_f) Q_g`. -/
def sequentialRouteViaMacro
    (T : ReachedTower Z X Y)
    (A B : StochasticKernel Z Z)
    (Uf : BlockLift Z X T.fine) : Kernel Z Y :=
  kernelComp
    (kernelComp
      (kernelComp A.val T.fine.qKernel)
      (T.inducedIntermediateKernel Uf B).val)
    T.top.qKernel

/-- Projection normal form `A Π_f B Q_h` of the staged route. -/
def sequentialRoute
    (T : ReachedTower Z X Y)
    (A B : StochasticKernel Z Z)
    (Uf : BlockLift Z X T.fine) : Kernel Z Y :=
  kernelComp
    (kernelComp
      (kernelComp A.val (reconstructionProjection T.fine Uf))
      B.val)
    T.composite.qKernel

/-- The literal macro route is exactly the projection normal form. -/
theorem sequentialRouteViaMacro_eq_sequentialRoute
    (T : ReachedTower Z X Y)
    (A B : StochasticKernel Z Z)
    (Uf : BlockLift Z X T.fine) :
    T.sequentialRouteViaMacro A B Uf = T.sequentialRoute A B Uf := by
  simp only [sequentialRouteViaMacro, sequentialRoute, inducedIntermediateKernel,
    reconstructionProjection, ReachedTower.composite, kernelComp_assoc]
  simp only [← ReachedLens.qKernel_then, StochasticKernel.comp_val,
    ReachedLens.stochasticKernel, BlockLift.weight, kernelComp_assoc]

/-- Signed staged-minus-direct route difference. -/
def routeDifference
    (T : ReachedTower Z X Y)
    (A B : StochasticKernel Z Z)
    (Uf : BlockLift Z X T.fine) : Kernel Z Y :=
  subKernel (T.sequentialRoute A B Uf) (T.directRoute A B)

/-- Closed-form route difference `A (Π_f-I) B Q_h`. -/
def closedFormDifference
    (T : ReachedTower Z X Y)
    (A B : StochasticKernel Z Z)
    (Uf : BlockLift Z X T.fine) : Kernel Z Y :=
  kernelComp
    (kernelComp
      (kernelComp A.val
        (subKernel (reconstructionProjection T.fine Uf)
          (identityKernel : Kernel Z Z)))
      B.val)
    T.composite.qKernel

/-- DLC-T2 closed form: `S-D = A (Π_f-I) B Q_h`. -/
theorem routeDifference_closed_form
    (T : ReachedTower Z X Y)
    (A B : StochasticKernel Z Z)
    (Uf : BlockLift Z X T.fine) :
    T.routeDifference A B Uf = T.closedFormDifference A B Uf := by
  unfold routeDifference sequentialRoute directRoute closedFormDifference
  simp only [kernelComp_right_sub, kernelComp_left_sub, kernelComp_identity]

/-- Relational presentation of a maximum-row route-mismatch bound. This avoids
choosing a concrete finite maximum in the foundational module while retaining
all exact inequality content. -/
def RouteMismatchBound
    (T : ReachedTower Z X Y)
    (A B : StochasticKernel Z Z)
    (Uf : BlockLift Z X T.fine)
    (c : Rat) : Prop :=
  RowTVBound (T.routeDifference A B Uf) c

/-- Further coarsening of the top lens. -/
def coarsenTop {W : Type x}
    (T : ReachedTower Z X Y)
    (r : ReachedLens Y W) : ReachedTower Z X W where
  fine := T.fine
  top := T.top.«then» r

/-- A generic signed readout bound survives any further deterministic top
coarsening. This is the Lean inequality form of top-lens monotonicity. -/
theorem rowTVBound_after_deterministic_readout
    {W : Type x} [Fintype W] [DecidableEq W]
    (D : Kernel Z Y)
    (r : ReachedLens Y W)
    (c : Rat)
    (hD : RowTVBound D c) :
    RowTVBound (kernelComp D r.qKernel) c := by
  intro z
  have h := tv_stochastic_right_contraction (D z) r.stochasticKernel
  exact le_trans h (hD z)

/-- The route difference of a top-coarsened tower is the old difference read
through the additional deterministic lens. -/
theorem routeDifference_coarsenTop
    {W : Type x} [Fintype W] [DecidableEq W]
    (T : ReachedTower Z X Y)
    (r : ReachedLens Y W)
    (A B : StochasticKernel Z Z)
    (Uf : BlockLift Z X T.fine) :
    (T.coarsenTop r).routeDifference A B Uf =
      kernelComp (T.routeDifference A B Uf) r.qKernel := by
  rw [routeDifference_closed_form, routeDifference_closed_form]
  simp only [closedFormDifference, coarsenTop, ReachedTower.composite, kernelComp_assoc]
  simp only [← ReachedLens.qKernel_then, kernelComp_assoc]

/-- Top-lens contraction in relational maximum-row form. -/
theorem topCoarsening_preserves_routeMismatchBound
    {W : Type x} [Fintype W] [DecidableEq W]
    (T : ReachedTower Z X Y)
    (r : ReachedLens Y W)
    (A B : StochasticKernel Z Z)
    (Uf : BlockLift Z X T.fine)
    (c : Rat)
    (hRM : T.RouteMismatchBound A B Uf c) :
    (T.coarsenTop r).RouteMismatchBound A B Uf c := by
  rw [RouteMismatchBound, routeDifference_coarsenTop]
  exact rowTVBound_after_deterministic_readout
    (T.routeDifference A B Uf) r c hRM

/-- Reconstruct a signed top-readout difference through one shared final lift. -/
def reconstructedRouteDifference
    (T : ReachedTower Z X Y)
    (A B : StochasticKernel Z Z)
    (Uf : BlockLift Z X T.fine)
    (Uh : BlockLift Z Y T.composite) : Kernel Z Z :=
  kernelComp (T.routeDifference A B Uf) Uh.weight

/-- Shared top reconstruction preserves the TV of every route-difference row
exactly, not merely by an inequality. -/
theorem sharedFinalLift_preserves_rowTV
    (T : ReachedTower Z X Y)
    (A B : StochasticKernel Z Z)
    (Uf : BlockLift Z X T.fine)
    (Uh : BlockLift Z Y T.composite)
    (z : Z) :
    tv ((T.reconstructedRouteDifference A B Uf Uh) z) =
      tv ((T.routeDifference A B Uf) z) := by
  change tv (BlockLift.reconstruct Uh ((T.routeDifference A B Uf) z)) =
    tv ((T.routeDifference A B Uf) z)
  exact Uh.tv_isometry ((T.routeDifference A B Uf) z)

/-- Shared reconstruction preserves every exact maximum-row bound in both
 directions. -/
theorem sharedFinalLift_routeMismatchBound_iff
    (T : ReachedTower Z X Y)
    (A B : StochasticKernel Z Z)
    (Uf : BlockLift Z X T.fine)
    (Uh : BlockLift Z Y T.composite)
    (c : Rat) :
    RowTVBound (T.reconstructedRouteDifference A B Uf Uh) c ↔
      T.RouteMismatchBound A B Uf c := by
  constructor
  · intro h
    intro z
    have hz : tv ((T.reconstructedRouteDifference A B Uf Uh) z) ≤ c := h z
    rw [sharedFinalLift_preserves_rowTV T A B Uf Uh z] at hz
    exact hz
  · intro h
    intro z
    have hz : tv ((T.routeDifference A B Uf) z) ≤ c := h z
    rw [← sharedFinalLift_preserves_rowTV T A B Uf Uh z] at hz
    exact hz

/-- DLC-T2 packages the two exact structural equalities. -/
theorem DLC_T2_exact_two_segment_route_mismatch
    (T : ReachedTower Z X Y)
    (A B : StochasticKernel Z Z)
    (Uf : BlockLift Z X T.fine) :
    T.sequentialRouteViaMacro A B Uf = T.sequentialRoute A B Uf ∧
      T.routeDifference A B Uf = T.closedFormDifference A B Uf :=
  ⟨T.sequentialRouteViaMacro_eq_sequentialRoute A B Uf,
   T.routeDifference_closed_form A B Uf⟩

/-- Equal-segment specialization used when a supplied stochastic kernel is
`P^τ` in the Foundations-I homogeneous setting. -/
theorem DLC_T2_equal_segment_specialization
    (T : ReachedTower Z X Y)
    (Pτ : StochasticKernel Z Z)
    (Uf : BlockLift Z X T.fine) :
    T.routeDifference Pτ Pτ Uf = T.closedFormDifference Pτ Pτ Uf :=
  T.routeDifference_closed_form Pτ Pτ Uf

end ReachedTower

end LadderCompose
