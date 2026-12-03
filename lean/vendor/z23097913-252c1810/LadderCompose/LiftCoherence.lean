import LadderCompose.CompositeLift

namespace LadderCompose

universe u v w

namespace ReachedTower

/-- Projection associated with an independently selected direct top lift. -/
def directTopProjection [Fintype Z] [Fintype Y] [DecidableEq Y]
    (T : ReachedTower Z X Y)
    (Uh : BlockLift Z Y T.composite) : Kernel Z Z :=
  reconstructionProjection T.composite Uh

/-- Every direct top package is automatically absorbed after the fine package:
`Π_f Π_h = Π_h`. -/
theorem fine_then_direct_absorbs [Fintype Z] [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y]
    (T : ReachedTower Z X Y)
    (Uf : BlockLift Z X T.fine)
    (Uh : BlockLift Z Y T.composite) :
    kernelComp (reconstructionProjection T.fine Uf)
      (T.directTopProjection Uh) = T.directTopProjection Uh := by
  simp only [ReachedTower.directTopProjection, reconstructionProjection,
    ReachedTower.composite, kernelComp_assoc]
  rw [← ReachedLens.qKernel_then]
  simp only [kernelComp_assoc]
  rw [← kernelComp_assoc Uf.weight T.fine.qKernel, Uf.section, identity_kernelComp]

/-- A reached deterministic kernel can be cancelled on the left. -/
theorem qKernel_left_cancel [Fintype Y] [DecidableEq Y]
    (h : ReachedLens Z Y) (K L : Kernel Y W)
    (eq : kernelComp h.qKernel K = kernelComp h.qKernel L) : K = L := by
  funext y w
  obtain ⟨z, hz⟩ := h.reached y
  have e := congrFun (congrFun eq z) w
  simpa [kernelComp, ReachedLens.qKernel, hz] using e

/-- The other absorption law is equivalent to stability of every direct top
prototype under fine reconstruction. -/
theorem direct_then_fine_iff_lift_stable [Fintype Z] [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y]
    (T : ReachedTower Z X Y)
    (Uf : BlockLift Z X T.fine)
    (Uh : BlockLift Z Y T.composite) :
    kernelComp (T.directTopProjection Uh) (reconstructionProjection T.fine Uf) =
        T.directTopProjection Uh ↔
    kernelComp Uh.weight (reconstructionProjection T.fine Uf) = Uh.weight := by
  constructor
  · intro hEq
    apply qKernel_left_cancel T.composite
    simpa [ReachedTower.directTopProjection, reconstructionProjection,
      kernelComp_assoc] using hEq
  · intro hEq
    simp only [ReachedTower.directTopProjection, reconstructionProjection,
      kernelComp_assoc] at hEq ⊢
    rw [hEq]

/-- Every direct top lift induces an intermediate lift by reading its top
prototype through the fine lens. -/
def inducedIntermediateLift [Fintype Z] [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y]
    (T : ReachedTower Z X Y)
    (Uh : BlockLift Z Y T.composite) : BlockLift X Y T.top where
  kernel := StochasticKernel.comp Uh.kernel T.fine.stochasticKernel
  supported := by
    intro y x hne
    classical
    by_contra hnot
    have hzero : (StochasticKernel.comp Uh.kernel T.fine.stochasticKernel).val y x = 0 := by
      simp only [StochasticKernel.comp_val, kernelComp]
      apply Finset.sum_eq_zero
      intro z hz
      by_cases hu : Uh.weight y z = 0
      · simp [hu]
      · have hhy : T.composite.map z = y := Uh.supported y z hu
        by_cases hfx : T.fine.map z = x
        · exfalso
          apply hnot
          simpa [ReachedTower.composite, ReachedLens.«then», Function.comp_apply, hfx] using hhy
        · show Uh.kernel.val y z * (if x = T.fine.map z then (1 : Rat) else 0) = 0
          rw [if_neg (fun h => hfx h.symm), mul_zero]
    exact hne hzero
  «section» := by
    calc
      kernelComp (kernelComp Uh.weight T.fine.qKernel) T.top.qKernel
          = kernelComp Uh.weight (kernelComp T.fine.qKernel T.top.qKernel) :=
            kernelComp_assoc Uh.weight T.fine.qKernel T.top.qKernel
      _ = kernelComp Uh.weight T.composite.qKernel := by
            rw [T.fine.qKernel_then T.top]
      _ = identityKernel := Uh.section

/-- The induced intermediate lift followed by the fine lift is direct-top
reconstruction after fine projection. -/
theorem inducedIntermediate_comp_fine [Fintype Z] [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y]
    (T : ReachedTower Z X Y)
    (Uf : BlockLift Z X T.fine)
    (Uh : BlockLift Z Y T.composite) :
    kernelComp (T.inducedIntermediateLift Uh).weight Uf.weight =
      kernelComp Uh.weight (reconstructionProjection T.fine Uf) := by
  show kernelComp (kernelComp Uh.weight T.fine.qKernel) Uf.weight =
    kernelComp Uh.weight (kernelComp T.fine.qKernel Uf.weight)
  exact kernelComp_assoc _ _ _

/-- A direct top lift factors through the chosen fine prototypes exactly when
it is stable under the fine reconstruction projection. -/
theorem directLift_factors_through_fine_iff_coherent
    [Fintype Z] [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y]
    (T : ReachedTower Z X Y)
    (Uf : BlockLift Z X T.fine)
    (Uh : BlockLift Z Y T.composite) :
    kernelComp (T.inducedIntermediateLift Uh).weight Uf.weight = Uh.weight ↔
      kernelComp Uh.weight (reconstructionProjection T.fine Uf) = Uh.weight := by
  rw [inducedIntermediate_comp_fine]

/-- DLC-T1B: arbitrary direct lifts have one free absorption side; the second
side is exactly lift coherence. -/
theorem DLC_T1B_direct_lift_coherence [Fintype Z] [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y]
    (T : ReachedTower Z X Y)
    (Uf : BlockLift Z X T.fine)
    (Uh : BlockLift Z Y T.composite) :
    kernelComp (reconstructionProjection T.fine Uf)
      (T.directTopProjection Uh) = T.directTopProjection Uh ∧
    (kernelComp (T.directTopProjection Uh) (reconstructionProjection T.fine Uf) =
        T.directTopProjection Uh ↔
      kernelComp Uh.weight (reconstructionProjection T.fine Uf) = Uh.weight) :=
  ⟨fine_then_direct_absorbs T Uf Uh,
   direct_then_fine_iff_lift_stable T Uf Uh⟩

end ReachedTower

end LadderCompose
