import LadderCompose.Stochastic

namespace LadderCompose

universe u v w

/-- A lens whose declared codomain is exactly reached. -/
structure ReachedLens (Z : Type u) (X : Type v) where
  map : Z → X
  reached : Function.Surjective map

namespace ReachedLens

/-- Deterministic pushforward kernel of a reached lens. -/
def qKernel [DecidableEq X] (f : ReachedLens Z X) : Kernel Z X :=
  fun z x => if x = f.map z then 1 else 0

/-- Deterministic lens kernels are stochastic. -/
def stochasticKernel [Fintype X] [DecidableEq X]
    (f : ReachedLens Z X) : StochasticKernel Z X where
  val := f.qKernel
  nonnegative := by
    intro z x
    unfold qKernel
    split <;> norm_num
  row_mass_one := by
    intro z
    simp [rowMass, qKernel]

/-- Composition of reached lenses is reached. -/
def «then» (f : ReachedLens Z X) (g : ReachedLens X Y) : ReachedLens Z Y where
  map := g.map ∘ f.map
  reached := by
    intro y
    obtain ⟨x, hx⟩ := g.reached y
    obtain ⟨z, hz⟩ := f.reached x
    exact ⟨z, by simp [Function.comp_apply, hz, hx]⟩

@[simp] theorem then_map (f : ReachedLens Z X) (g : ReachedLens X Y) (z : Z) :
    (f.«then» g).map z = g.map (f.map z) := rfl

/-- Deterministic readout kernels compose exactly on reached carriers. -/
theorem qKernel_then [Fintype X] [DecidableEq X] [DecidableEq Y]
    (f : ReachedLens Z X) (g : ReachedLens X Y) :
    kernelComp (f.qKernel) (g.qKernel) = (f.«then» g).qKernel := by
  classical
  funext z y
  simp only [kernelComp, qKernel, ReachedLens.«then», Function.comp_apply]
  rw [Finset.sum_eq_single (f.map z)]
  · simp
  · intro b _ hb
    simp [hb]
  · intro h
    exact absurd (Finset.mem_univ _) h

end ReachedLens

/-- A reached two-rung tower. -/
structure ReachedTower (Z : Type u) (X : Type v) (Y : Type w) where
  fine : ReachedLens Z X
  top : ReachedLens X Y

namespace ReachedTower

abbrev composite (T : ReachedTower Z X Y) : ReachedLens Z Y := T.fine.«then» T.top

/-- DLC-T0: the deterministic lens part of every reached tower composes. -/
theorem DLC_T0_reached_tower_normal_form [Fintype X] [DecidableEq X] [DecidableEq Y]
    (T : ReachedTower Z X Y) :
    kernelComp T.fine.qKernel T.top.qKernel = T.composite.qKernel :=
  ReachedLens.qKernel_then T.fine T.top

end ReachedTower

end LadderCompose
