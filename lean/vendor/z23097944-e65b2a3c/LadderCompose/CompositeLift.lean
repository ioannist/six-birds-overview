import LadderCompose.Projection

namespace LadderCompose

universe u v w

namespace BlockLift

/-- Composite of two exact block lifts. -/
def comp [Fintype Z] [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y]
    (T : ReachedTower Z X Y)
    (Uf : BlockLift Z X T.fine)
    (Ug : BlockLift X Y T.top) :
    BlockLift Z Y T.composite where
  kernel := StochasticKernel.comp Ug.kernel Uf.kernel
  supported := by
    intro y z hne
    classical
    by_contra hnot
    have hzero : (StochasticKernel.comp Ug.kernel Uf.kernel).val y z = 0 := by
      simp only [StochasticKernel.comp_val, kernelComp]
      apply Finset.sum_eq_zero
      intro x hx
      by_cases hg : Ug.weight y x = 0
      · simp [hg]
      · have hgy : T.top.map x = y := Ug.supported y x hg
        by_cases hf : Uf.weight x z = 0
        · simp [hf]
        · have hfx : T.fine.map z = x := Uf.supported x z hf
          exfalso
          apply hnot
          simp [ReachedTower.composite, ReachedLens.«then», Function.comp_apply, hfx, hgy]
    exact hne hzero
  «section» := by
    calc
      kernelComp (kernelComp Ug.weight Uf.weight) T.composite.qKernel
          = kernelComp Ug.weight
              (kernelComp Uf.weight
                (kernelComp T.fine.qKernel T.top.qKernel)) := by
                  simp only [ReachedTower.composite, ReachedLens.qKernel_then,
                    kernelComp_assoc]
      _ = kernelComp Ug.weight T.top.qKernel := by
            rw [← kernelComp_assoc Uf.weight T.fine.qKernel T.top.qKernel,
              Uf.section, identity_kernelComp]
      _ = identityKernel := Ug.section

@[simp] theorem comp_weight [Fintype Z] [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y]
    (T : ReachedTower Z X Y)
    (Uf : BlockLift Z X T.fine)
    (Ug : BlockLift X Y T.top) :
    (BlockLift.comp T Uf Ug).weight = kernelComp Ug.weight Uf.weight := rfl

end BlockLift

namespace ReachedTower

/-- Projection of the canonical composite lift. -/
def compositeProjection [Fintype Z] [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y]
    (T : ReachedTower Z X Y)
    (Uf : BlockLift Z X T.fine)
    (Ug : BlockLift X Y T.top) : Kernel Z Z :=
  reconstructionProjection T.composite (BlockLift.comp T Uf Ug)

/-- Fine projection followed by canonical top projection is the top projection. -/
theorem fine_then_composite_absorbs [Fintype Z] [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y]
    (T : ReachedTower Z X Y)
    (Uf : BlockLift Z X T.fine)
    (Ug : BlockLift X Y T.top) :
    kernelComp (reconstructionProjection T.fine Uf)
      (T.compositeProjection Uf Ug) = T.compositeProjection Uf Ug := by
  simp only [ReachedTower.compositeProjection, reconstructionProjection,
    BlockLift.comp_weight, ReachedTower.composite, kernelComp_assoc]
  rw [← ReachedLens.qKernel_then]
  simp only [kernelComp_assoc]
  rw [← kernelComp_assoc Uf.weight T.fine.qKernel, Uf.section, identity_kernelComp]

/-- Canonical top projection followed by the fine projection is also absorbed. -/
theorem composite_then_fine_absorbs [Fintype Z] [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y]
    (T : ReachedTower Z X Y)
    (Uf : BlockLift Z X T.fine)
    (Ug : BlockLift X Y T.top) :
    kernelComp (T.compositeProjection Uf Ug)
      (reconstructionProjection T.fine Uf) = T.compositeProjection Uf Ug := by
  simp only [ReachedTower.compositeProjection, reconstructionProjection,
    BlockLift.comp_weight, ReachedTower.composite, kernelComp_assoc]
  rw [← kernelComp_assoc Uf.weight T.fine.qKernel, Uf.section, identity_kernelComp]

/-- DLC-T1A: canonical composite lifts are lawful and two-sided coherent. -/
theorem DLC_T1A_composite_lift_and_absorption [Fintype Z] [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y]
    (T : ReachedTower Z X Y)
    (Uf : BlockLift Z X T.fine)
    (Ug : BlockLift X Y T.top) :
    kernelComp (reconstructionProjection T.fine Uf) (T.compositeProjection Uf Ug) =
        T.compositeProjection Uf Ug ∧
    kernelComp (T.compositeProjection Uf Ug) (reconstructionProjection T.fine Uf) =
        T.compositeProjection Uf Ug :=
  ⟨fine_then_composite_absorbs T Uf Ug,
   composite_then_fine_absorbs T Uf Ug⟩

end ReachedTower

end LadderCompose
