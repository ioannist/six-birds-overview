import LadderCompose.ProductBound

namespace LadderCompose

universe u v w x

/-- Exact constancy of a downstream row kernel on every fine-lens fiber. -/
def FiberConstant
    (f : ReachedLens Z X) (K : Kernel Z Y) : Prop :=
  ∀ z z', f.map z = f.map z' → K z = K z'

/-- Proof-bearing factorization of a downstream readout through the reached
fine quotient. -/
structure DownstreamFactorization
    {Z : Type u} {X : Type v} {Y : Type w}
    [Fintype X] [DecidableEq X]
    (f : ReachedLens Z X) (K : Kernel Z Y) where
  factor : Kernel X Y
  commutes : kernelComp f.qKernel factor = K

namespace ReachedTower

variable {Z : Type u} {X : Type v} {Y : Type w}
variable [Fintype Z] [Fintype X] [Fintype Y]
variable [DecidableEq Z] [DecidableEq X] [DecidableEq Y]

/-- The downstream defect before an incoming segment is applied. -/
def baseRouteDefect
    (T : ReachedTower Z X Y)
    (B : StochasticKernel Z Z)
    (Uf : BlockLift Z X T.fine) : Kernel Z Y :=
  kernelComp
    (subKernel (reconstructionProjection T.fine Uf)
      (identityKernel : Kernel Z Z))
    (T.relativeReadout B)

/-- Exact universal-incoming composability: every stochastic incoming segment
sees zero route difference. -/
def UniversalIncomingComposable
    (T : ReachedTower Z X Y)
    (B : StochasticKernel Z Z)
    (Uf : BlockLift Z X T.fine) : Prop :=
  ∀ A : StochasticKernel Z Z,
    T.routeDifference A B Uf = zeroKernel Z Y

/-- Semantic zero top-relative lumpability. This is the equality form of the
zero pair-diameter condition. -/
def RelativeLumpabilityZero
    (T : ReachedTower Z X Y)
    (B : StochasticKernel Z Z) : Prop :=
  FiberConstant T.fine (T.relativeReadout B)

/-- Semantic zero ordinary strong lumpability at the full fine readout. -/
def StrongLumpabilityZero
    (T : ReachedTower Z X Y)
    (B : StochasticKernel Z Z) : Prop :=
  FiberConstant T.fine (T.ordinaryFineReadout B)

/-- The closed-form route difference is the incoming kernel followed by the
base route defect. -/
theorem routeDifference_eq_incoming_then_base
    (T : ReachedTower Z X Y)
    (A B : StochasticKernel Z Z)
    (Uf : BlockLift Z X T.fine) :
    T.routeDifference A B Uf = kernelComp A.val (T.baseRouteDefect B Uf) := by
  rw [T.routeDifference_closed_form A B Uf]
  simp [closedFormDifference, baseRouteDefect, relativeReadout,
    kernelComp_assoc]

/-- Factorization through the fine quotient forces invariance under the fine
reconstruction projection. -/
theorem projectionFixes_of_factorization
    (T : ReachedTower Z X Y)
    (B : StochasticKernel Z Z)
    (Uf : BlockLift Z X T.fine)
    (fac : DownstreamFactorization T.fine (T.relativeReadout B)) :
    kernelComp (reconstructionProjection T.fine Uf) (T.relativeReadout B) =
      T.relativeReadout B := by
  calc
    kernelComp (reconstructionProjection T.fine Uf) (T.relativeReadout B)
        = kernelComp
            (kernelComp T.fine.qKernel Uf.weight)
            (kernelComp T.fine.qKernel fac.factor) := by
              rw [fac.commutes]
              rfl
    _ = kernelComp T.fine.qKernel
          (kernelComp (kernelComp Uf.weight T.fine.qKernel) fac.factor) := by
            simp only [kernelComp_assoc]
    _ = kernelComp T.fine.qKernel fac.factor := by simp [Uf.section]
    _ = T.relativeReadout B := fac.commutes

/-- Projection invariance supplies a canonical factor through the fine
quotient, namely `U_f` followed by the downstream readout. -/
def factorization_of_projectionFixes
    (T : ReachedTower Z X Y)
    (B : StochasticKernel Z Z)
    (Uf : BlockLift Z X T.fine)
    (hfix : kernelComp (reconstructionProjection T.fine Uf)
      (T.relativeReadout B) = T.relativeReadout B) :
    DownstreamFactorization T.fine (T.relativeReadout B) where
  factor := kernelComp Uf.weight (T.relativeReadout B)
  commutes := by
    simpa [reconstructionProjection, kernelComp_assoc] using hfix

/-- Exact factorization and projection-invariance are equivalent. -/
theorem factorization_iff_projectionFixes
    (T : ReachedTower Z X Y)
    (B : StochasticKernel Z Z)
    (Uf : BlockLift Z X T.fine) :
    Nonempty (DownstreamFactorization T.fine (T.relativeReadout B)) ↔
      kernelComp (reconstructionProjection T.fine Uf) (T.relativeReadout B) =
        T.relativeReadout B := by
  constructor
  · exact fun ⟨h⟩ => T.projectionFixes_of_factorization B Uf h
  · exact fun h => ⟨T.factorization_of_projectionFixes B Uf h⟩

/-- A factorized downstream readout makes every incoming route exact. -/
theorem universalComposable_of_factorization
    (T : ReachedTower Z X Y)
    (B : StochasticKernel Z Z)
    (Uf : BlockLift Z X T.fine)
    (fac : DownstreamFactorization T.fine (T.relativeReadout B)) :
    T.UniversalIncomingComposable B Uf := by
  intro A
  have hfix := T.projectionFixes_of_factorization B Uf fac
  rw [T.routeDifference_eq_incoming_then_base A B Uf]
  have hbase : T.baseRouteDefect B Uf = zeroKernel Z Y := by
    unfold baseRouteDefect
    rw [kernelComp_left_sub, hfix, identity_kernelComp, subKernel_self]
  rw [hbase, kernelComp_zero_right]

/-- Universal incoming exactness exposes the base defect by choosing the
identity incoming kernel. -/
theorem baseDefect_zero_of_universalComposable
    (T : ReachedTower Z X Y)
    (B : StochasticKernel Z Z)
    (Uf : BlockLift Z X T.fine)
    (h : T.UniversalIncomingComposable B Uf) :
    T.baseRouteDefect B Uf = zeroKernel Z Y := by
  have hid := h (StochasticKernel.identity : StochasticKernel Z Z)
  rw [T.routeDifference_eq_incoming_then_base
    (StochasticKernel.identity : StochasticKernel Z Z) B Uf] at hid
  simpa using hid

/-- A zero base defect is exactly projection invariance. -/
theorem projectionFixes_of_baseDefect_zero
    (T : ReachedTower Z X Y)
    (B : StochasticKernel Z Z)
    (Uf : BlockLift Z X T.fine)
    (hzero : T.baseRouteDefect B Uf = zeroKernel Z Y) :
    kernelComp (reconstructionProjection T.fine Uf) (T.relativeReadout B) =
      T.relativeReadout B := by
  have hsub :
      subKernel
        (kernelComp (reconstructionProjection T.fine Uf) (T.relativeReadout B))
        (T.relativeReadout B) = zeroKernel Z Y := by
    simpa [baseRouteDefect, kernelComp_left_sub] using hzero
  funext z y
  have hzy := congrFun (congrFun hsub z) y
  have hzy' :
      kernelComp (reconstructionProjection T.fine Uf) (T.relativeReadout B) z y -
        T.relativeReadout B z y = 0 := by
    simpa [subKernel, zeroKernel] using hzy
  exact sub_eq_zero.mp hzy'

/-- Universal incoming composability is equivalent to quotient factorization. -/
theorem universalComposable_iff_factorization
    (T : ReachedTower Z X Y)
    (B : StochasticKernel Z Z)
    (Uf : BlockLift Z X T.fine) :
    T.UniversalIncomingComposable B Uf ↔
      Nonempty (DownstreamFactorization T.fine (T.relativeReadout B)) := by
  constructor
  · intro h
    exact ⟨T.factorization_of_projectionFixes B Uf
      (T.projectionFixes_of_baseDefect_zero B Uf
        (T.baseDefect_zero_of_universalComposable B Uf h))⟩
  · exact fun ⟨h⟩ => T.universalComposable_of_factorization B Uf h

/-- A downstream factorization is constant on every fine fiber. -/
theorem fiberConstant_of_factorization
    (T : ReachedTower Z X Y)
    (B : StochasticKernel Z Z)
    (fac : DownstreamFactorization T.fine (T.relativeReadout B)) :
    T.RelativeLumpabilityZero B := by
  intro z z' hzz
  rw [← fac.commutes]
  funext y
  simp [kernelComp, ReachedLens.qKernel, hzz]

/-- Exact fiber constancy is represented by a reached quotient factor. -/
noncomputable def factorization_of_fiberConstant
    (T : ReachedTower Z X Y)
    (B : StochasticKernel Z Z)
    (h : T.RelativeLumpabilityZero B) :
    DownstreamFactorization T.fine (T.relativeReadout B) := by
  classical
  let rep : X → Z := fun x => Classical.choose (T.fine.reached x)
  let Kbar : Kernel X Y := fun x => (T.relativeReadout B) (rep x)
  refine ⟨Kbar, ?_⟩
  funext z y
  have hrep : T.fine.map (rep (T.fine.map z)) = T.fine.map z :=
    Classical.choose_spec (T.fine.reached (T.fine.map z))
  have hk := h (rep (T.fine.map z)) z hrep
  have hky := congrFun hk y
  simpa [Kbar, rep, kernelComp, ReachedLens.qKernel] using hky

/-- Zero relative lumpability, factorization, and universal exactness coincide. -/
theorem DLC_T5_universal_composability_classification
    (T : ReachedTower Z X Y)
    (B : StochasticKernel Z Z)
    (Uf : BlockLift Z X T.fine) :
    T.RelativeLumpabilityZero B ↔
      Nonempty (DownstreamFactorization T.fine (T.relativeReadout B)) ∧
      T.UniversalIncomingComposable B Uf := by
  constructor
  · intro h
    let fac := T.factorization_of_fiberConstant B h
    exact ⟨⟨fac⟩, T.universalComposable_of_factorization B Uf fac⟩
  · intro h
    exact h.1.elim (fun fac => T.fiberConstant_of_factorization B fac)

/-- Universal incoming exactness alone characterizes relative zero lumpability.
The identity incoming kernel exposes the base defect in the reverse direction. -/
theorem universalIncomingComposable_iff_relativeLumpabilityZero
    (T : ReachedTower Z X Y)
    (B : StochasticKernel Z Z)
    (Uf : BlockLift Z X T.fine) :
    T.UniversalIncomingComposable B Uf ↔ T.RelativeLumpabilityZero B := by
  constructor
  · intro h
    obtain ⟨fac⟩ := (T.universalComposable_iff_factorization B Uf).mp h
    exact T.fiberConstant_of_factorization B fac
  · intro h
    exact ((T.DLC_T5_universal_composability_classification B Uf).mp h).2

/-- The quotient factorization is an equivalent form of universal exactness. -/
theorem universalIncomingComposable_iff_factorization_proved
    (T : ReachedTower Z X Y)
    (B : StochasticKernel Z Z)
    (Uf : BlockLift Z X T.fine) :
    T.UniversalIncomingComposable B Uf ↔
      Nonempty (DownstreamFactorization T.fine (T.relativeReadout B)) :=
  T.universalComposable_iff_factorization B Uf

/-- Ordinary zero lumpability survives every declared top readout. -/
theorem relativeZero_of_strongZero
    (T : ReachedTower Z X Y)
    (B : StochasticKernel Z Z)
    (h : T.StrongLumpabilityZero B) :
    T.RelativeLumpabilityZero B := by
  intro z z' hzz
  rw [T.relativeReadout_eq_ordinary_then_top B]
  have hk := h z z' hzz
  show rowMul (T.ordinaryFineReadout B z) T.top.qKernel =
    rowMul (T.ordinaryFineReadout B z') T.top.qKernel
  rw [hk]

/-- Ordinary strong lumpability therefore supplies universal composability for
this and every further top lens. -/
theorem universalComposable_of_strongLumpability
    (T : ReachedTower Z X Y)
    (B : StochasticKernel Z Z)
    (Uf : BlockLift Z X T.fine)
    (h : T.StrongLumpabilityZero B) :
    T.UniversalIncomingComposable B Uf := by
  have hrel := T.relativeZero_of_strongZero B h
  exact ((T.DLC_T5_universal_composability_classification B Uf).mp hrel).2

end ReachedTower

end LadderCompose
