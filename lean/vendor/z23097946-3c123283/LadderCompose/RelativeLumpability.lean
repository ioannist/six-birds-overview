import LadderCompose.FiniteTransport

namespace LadderCompose

universe u v w

/-- Every same-fiber pair of output rows is within `c` in TV. This relational
form represents the finite maximum without choosing it in the foundational API. -/
def FiberDiameterBound
    {Z : Type u} {X : Type v} {Y : Type w}
    [Fintype Y]
    (f : ReachedLens Z X) (K : Kernel Z Y) (c : Rat) : Prop :=
  ∀ z z', f.map z = f.map z' → tv (subRow (K z) (K z')) ≤ c

/-- The same coefficient controls every proof-carrying within-fiber transport
row. -/
def TransportRestrictedOperatorBound
    {Z : Type u} {X : Type v} {Y : Type w}
    [Fintype Z] [Fintype Y] [DecidableEq Z]
    (f : ReachedLens Z X) (K : Kernel Z Y) (c : Rat) : Prop :=
  ∀ e, FiberTransportDecomposition f e → tv (rowMul e K) ≤ tv e * c

/-- The unrestricted block-balanced operator statement. -/
def BlockBalancedOperatorBound
    {Z : Type u} {X : Type v} {Y : Type w}
    [Fintype Z] [Fintype X] [Fintype Y]
    [DecidableEq Z] [DecidableEq X]
    (f : ReachedLens Z X) (K : Kernel Z Y) (c : Rat) : Prop :=
  ∀ e, BlockBalanced f e → tv (rowMul e K) ≤ tv e * c

/-- A complete exact coefficient receipt: an upper pair bound plus a normalized
block-balanced row attaining it. On finite carriers, a maximizing same-fiber
Dirac difference supplies the lower witness. -/
structure ExactRestrictedCoefficient
    {Z : Type u} {X : Type v} {Y : Type w}
    [Fintype Z] [Fintype X] [Fintype Y]
    [DecidableEq Z] [DecidableEq X]
    (f : ReachedLens Z X) (K : Kernel Z Y) (c : Rat) where
  pairUpper : FiberDiameterBound f K c
  witness : Row Z
  witnessBalanced : BlockBalanced f witness
  witnessUnitTV : tv witness = 1
  witnessAttains : tv (rowMul witness K) = c

namespace FiberDifferenceTerm

/-- Acting on one weighted pair term is the weighted difference of the two
output rows. -/
theorem rowMul_term
    {Z : Type u} {X : Type v} {Y : Type w}
    [Fintype Z] [DecidableEq Z]
    {f : ReachedLens Z X}
    (t : FiberDifferenceTerm f) (K : Kernel Z Y) :
    rowMul t.row K = scaleRow t.weight (subRow (K t.left) (K t.right)) := by
  simp [FiberDifferenceTerm.row, rowMul_scale, rowMul_subRow]

end FiberDifferenceTerm

/-- A finite list of same-fiber transport terms obeys the pair-diameter bound. -/
theorem sumFiberTerms_action_bound
    {Z : Type u} {X : Type v} {Y : Type w}
    [Fintype Z] [Fintype Y] [DecidableEq Z]
    {f : ReachedLens Z X}
    (K : Kernel Z Y) (c : Rat) (hc : 0 ≤ c)
    (hdiam : FiberDiameterBound f K c) :
    ∀ ts : List (FiberDifferenceTerm f),
      tv (rowMul (sumFiberTerms ts) K) ≤ fiberWeightSum ts * c := by
  intro ts
  induction ts with
  | nil =>
      have h : rowMul (zeroRow Z) K = zeroRow Y := by
        funext y
        simp [rowMul, zeroRow]
      simp [sumFiberTerms, fiberWeightSum, h]
  | cons t ts ih =>
      rw [sumFiberTerms, rowMul_addRow]
      calc
        tv (addRow (rowMul t.row K) (rowMul (sumFiberTerms ts) K))
            ≤ tv (rowMul t.row K) + tv (rowMul (sumFiberTerms ts) K) :=
              tv_add_le _ _
        _ ≤ t.weight * c + fiberWeightSum ts * c := by
          apply add_le_add
          · rw [t.rowMul_term K, tv_scale_of_nonneg t.weight t.weight_nonnegative]
            exact mul_le_mul_of_nonneg_left
              (hdiam t.left t.right t.sameFiber) t.weight_nonnegative
          · exact ih
        _ = fiberWeightSum (t :: ts) * c := by
          simp [fiberWeightSum, add_mul]

/-- Pair diameter gives the exact upper bound on every certified transport row. -/
theorem fiberDiameter_implies_transportRestricted
    {Z : Type u} {X : Type v} {Y : Type w}
    [Fintype Z] [Fintype Y] [DecidableEq Z]
    (f : ReachedLens Z X) (K : Kernel Z Y) (c : Rat) (hc : 0 ≤ c)
    (hdiam : FiberDiameterBound f K c) :
    TransportRestrictedOperatorBound f K c := by
  intro e d
  have h := sumFiberTerms_action_bound K c hc hdiam d.terms
  rw [d.reconstruct, d.weight_exact] at h
  exact h

/-- Once finite transport completeness is supplied, the same pair coefficient
controls every row satisfying the direct block-balance equation. -/
theorem fiberDiameter_implies_blockBalancedOperator
    {Z : Type u} {X : Type v} {Y : Type w}
    [Fintype Z] [Fintype X] [Fintype Y]
    [DecidableEq Z] [DecidableEq X]
    (f : ReachedLens Z X) (K : Kernel Z Y) (c : Rat) (hc : 0 ≤ c)
    (hcomplete : TransportComplete f)
    (hdiam : FiberDiameterBound f K c) :
    BlockBalancedOperatorBound f K c := by
  intro e he
  obtain ⟨d⟩ := hcomplete e he
  exact fiberDiameter_implies_transportRestricted f K c hc hdiam e d

/-- The finite same-fiber diameter controls every balanced row, with no
transport certificate, including positive and zero diameters. -/
theorem fiberDiameter_implies_blockBalancedOperator_proved
    {Z : Type u} {X : Type v} {Y : Type w}
    [Fintype Z] [Fintype X] [Fintype Y]
    [DecidableEq Z] [DecidableEq X]
    (f : ReachedLens Z X) (K : Kernel Z Y) (c : Rat) (hc : 0 ≤ c)
    (hdiam : FiberDiameterBound f K c) :
    BlockBalancedOperatorBound f K c :=
  fiberDiameter_implies_blockBalancedOperator f K c hc
    (FiniteFiberTransport.transportComplete f) hdiam

/-- On a discrete (injective) lens, every balanced row vanishes, so the
restricted bound includes the zero-diameter case without a unit witness. -/
theorem blockBalancedOperatorBound_of_injective
    {Z : Type u} {X : Type v} {Y : Type w}
    [Fintype Z] [Fintype X] [Fintype Y]
    [DecidableEq Z] [DecidableEq X]
    (f : ReachedLens Z X) (K : Kernel Z Y)
    (hinj : Function.Injective f.map) (c : Rat) (hc : 0 ≤ c) :
    BlockBalancedOperatorBound f K c := by
  intro e he
  have hezero : e = zeroRow Z := by
    funext z
    have h := congrFun he (f.map z)
    have hsingle : rowMul e f.qKernel (f.map z) = e z := by
      simp only [rowMul, ReachedLens.qKernel]
      calc
        (∑ w, e w * if f.map z = f.map w then 1 else 0)
            = ∑ w, if w = z then e w else 0 := by
              apply Finset.sum_congr rfl
              intro w _
              by_cases hw : w = z
              · subst w; simp
              · have hne : f.map z ≠ f.map w := fun hmap => hw (hinj hmap.symm)
                simp [hw, hne]
        _ = e z := by simp
    rw [hsingle] at h
    simpa [zeroRow] using h
  subst e
  have hmul : rowMul (zeroRow Z) K = zeroRow Y := by
    funext y
    simp [rowMul, zeroRow]
  rw [hmul, tv_zero, tv_zero, zero_mul]

/-- Zero pair diameter controls every balanced row, including cases with no
normalized balanced witness. -/
theorem blockBalancedOperatorBound_zero_of_zeroDiameter
    {Z : Type u} {X : Type v} {Y : Type w}
    [Fintype Z] [Fintype X] [Fintype Y]
    [DecidableEq Z] [DecidableEq X]
    (f : ReachedLens Z X) (K : Kernel Z Y)
    (hdiam : FiberDiameterBound f K 0) :
    BlockBalancedOperatorBound f K 0 := by
  classical
  have hzero {r : Row Y} (hr : tv r ≤ 0) : r = zeroRow Y := by
    have htv : tv r = 0 := le_antisymm hr (tv_nonnegative r)
    have hl1 : l1 r = 0 := by
      unfold tv at htv
      linarith
    funext y
    have hnonneg : ∀ v ∈ (Finset.univ : Finset Y), 0 ≤ |r v| :=
      fun v _ => abs_nonneg (r v)
    have hy := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hl1 y (Finset.mem_univ y)
    simpa [zeroRow] using (abs_eq_zero.mp hy)
  let rep : X → Z := fun x => Classical.choose (f.reached x)
  let Kbar : Kernel X Y := fun x => K (rep x)
  have hfac : kernelComp f.qKernel Kbar = K := by
    funext z y
    have hrep : f.map (rep (f.map z)) = f.map z :=
      Classical.choose_spec (f.reached (f.map z))
    have hk : K (rep (f.map z)) = K z := by
      have hd := hdiam (rep (f.map z)) z hrep
      have hz := hzero hd
      funext v
      have hv := congrFun hz v
      exact sub_eq_zero.mp (by simpa [subRow, zeroRow] using hv)
    have hky := congrFun hk y
    simpa [Kbar, rep, kernelComp, ReachedLens.qKernel] using hky
  intro e he
  have hz : rowMul e K = zeroRow Y := by
    rw [← hfac, ← rowMul_kernelComp]
    unfold BlockBalanced at he
    rw [he]
    funext y
    simp [rowMul, zeroRow]
  rw [hz, tv_zero, mul_zero]

/-- A certificate gives the pair upper bound and an attaining normalized row. -/
theorem exactRestrictedCoefficient_pair_spec
    {Z : Type u} {X : Type v} {Y : Type w}
    [Fintype Z] [Fintype X] [Fintype Y]
    [DecidableEq Z] [DecidableEq X]
    (f : ReachedLens Z X) (K : Kernel Z Y) (c : Rat)
    (cert : ExactRestrictedCoefficient f K c) :
    FiberDiameterBound f K c ∧
      ∃ e, BlockBalanced f e ∧ tv e = 1 ∧ tv (rowMul e K) = c :=
  ⟨cert.pairUpper,
   ⟨cert.witness, cert.witnessBalanced, cert.witnessUnitTV, cert.witnessAttains⟩⟩

/-- With transport completeness, the proof-carrying pair coefficient is exactly
the least constant controlling every block-balanced row. -/
theorem exactRestrictedCoefficient_operator_spec
    {Z : Type u} {X : Type v} {Y : Type w}
    [Fintype Z] [Fintype X] [Fintype Y]
    [DecidableEq Z] [DecidableEq X]
    (f : ReachedLens Z X) (K : Kernel Z Y) (c : Rat)
    (cert : ExactRestrictedCoefficient f K c)
    (hcomplete : TransportComplete f) :
    BlockBalancedOperatorBound f K c ∧
      ∀ d, BlockBalancedOperatorBound f K d → c ≤ d := by
  have hc : 0 ≤ c := by
    rw [← cert.witnessAttains]
    exact tv_nonnegative _
  constructor
  · exact fiberDiameter_implies_blockBalancedOperator
      f K c hc hcomplete cert.pairUpper
  · intro d hd
    have hw := hd cert.witness cert.witnessBalanced
    rw [cert.witnessUnitTV, cert.witnessAttains] at hw
    simpa using hw

namespace ReachedTower

variable {Z : Type u} {X : Type v} {Y : Type w}
variable [Fintype Z] [Fintype X] [Fintype Y]
variable [DecidableEq Z] [DecidableEq X] [DecidableEq Y]

/-- Downstream stochastic readout relative to the actual composite top lens. -/
def relativeReadout
    (T : ReachedTower Z X Y) (B : StochasticKernel Z Z) : Kernel Z Y :=
  kernelComp B.val T.composite.qKernel

/-- Downstream stochastic readout at the full intermediate lens. -/
def ordinaryFineReadout
    (T : ReachedTower Z X Y) (B : StochasticKernel Z Z) : Kernel Z X :=
  kernelComp B.val T.fine.qKernel

/-- Relational top-relative lumpability coefficient. -/
def RelativeLumpabilityBound
    (T : ReachedTower Z X Y) (B : StochasticKernel Z Z) (c : Rat) : Prop :=
  FiberDiameterBound T.fine (T.relativeReadout B) c

/-- Relational ordinary fine strong-lumpability coefficient. -/
def OrdinaryLumpabilityBound
    (T : ReachedTower Z X Y) (B : StochasticKernel Z Z) (c : Rat) : Prop :=
  FiberDiameterBound T.fine (T.ordinaryFineReadout B) c

/-- The relative top readout is the ordinary fine readout followed by `Q_g`. -/
theorem relativeReadout_eq_ordinary_then_top
    (T : ReachedTower Z X Y) (B : StochasticKernel Z Z) :
    T.relativeReadout B = kernelComp (T.ordinaryFineReadout B) T.top.qKernel := by
  simp [relativeReadout, ordinaryFineReadout, ReachedTower.composite,
    ReachedLens.qKernel_then, kernelComp_assoc]

/-- Ordinary fine lumpability controls every further top-relative coefficient. -/
theorem relativeLumpability_of_ordinary
    (T : ReachedTower Z X Y) (B : StochasticKernel Z Z) (c : Rat)
    (h : T.OrdinaryLumpabilityBound B c) :
    T.RelativeLumpabilityBound B c := by
  intro z z' hsame
  have hp := h z z' hsame
  have hc := tv_stochastic_right_contraction
    (subRow ((T.ordinaryFineReadout B) z) ((T.ordinaryFineReadout B) z'))
    T.top.stochasticKernel
  rw [rowMul_subRow] at hc
  rw [relativeReadout_eq_ordinary_then_top] at *
  exact le_trans hc hp

/-- Stable release name for the ordinary-to-relative contraction theorem. -/
theorem relativeLumpabilityBound_of_ordinary
    (T : ReachedTower Z X Y) (B : StochasticKernel Z Z) (c : Rat)
    (h : T.OrdinaryLumpabilityBound B c) :
    T.RelativeLumpabilityBound B c :=
  T.relativeLumpability_of_ordinary B c h

/-- DLC-T3B: the pair diameter is the exact restricted operator coefficient. -/
theorem DLC_T3B_exact_restricted_operator_norm
    (T : ReachedTower Z X Y) (B : StochasticKernel Z Z)
    (c : Rat)
    (cert : ExactRestrictedCoefficient T.fine (T.relativeReadout B) c)
    (hcomplete : TransportComplete T.fine) :
    BlockBalancedOperatorBound T.fine (T.relativeReadout B) c ∧
      ∀ d, BlockBalancedOperatorBound T.fine (T.relativeReadout B) d → c ≤ d :=
  exactRestrictedCoefficient_operator_spec
    T.fine (T.relativeReadout B) c cert hcomplete

/-- The unrestricted upper coefficient bound from the finite same-fiber
diameter, with the exact transport construction internalized. -/
theorem DLC_T3B_restricted_operator_bound_proved
    (T : ReachedTower Z X Y) (B : StochasticKernel Z Z)
    (c : Rat) (hc : 0 ≤ c)
    (hdiam : T.RelativeLumpabilityBound B c) :
    BlockBalancedOperatorBound T.fine (T.relativeReadout B) c :=
  fiberDiameter_implies_blockBalancedOperator_proved
    T.fine (T.relativeReadout B) c hc hdiam

end ReachedTower

end LadderCompose
