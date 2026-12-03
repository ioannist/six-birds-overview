import LadderCompose.RouteMismatch

namespace LadderCompose

universe u v w

/-- A signed row is balanced in every fine fiber exactly when its immediate
`Q_f` readout vanishes. -/
def BlockBalanced [Fintype Z] [Fintype X] [DecidableEq X]
    (f : ReachedLens Z X) (e : Row Z) : Prop :=
  rowMul e f.qKernel = zeroRow X

/-- Descriptive alias retained by the Phase-3 documentation. -/
abbrev ReadoutBalanced [Fintype Z] [Fintype X] [DecidableEq X]
    (f : ReachedLens Z X) (e : Row Z) : Prop :=
  BlockBalanced f e

/-- Fine-block balance implies zero total signed mass. This is the mass
identity needed when matching positive and negative parts of a row. -/
theorem blockBalanced_rowMass_zero
    [Fintype Z] [Fintype X] [DecidableEq X]
    (f : ReachedLens Z X) (e : Row Z)
    (he : BlockBalanced f e) : rowMass e = 0 := by
  have h := StochasticKernel.rowMass_rowMul e f.stochasticKernel
  change rowMass (rowMul e f.qKernel) = rowMass e at h
  unfold BlockBalanced at he
  rw [he] at h
  simpa [rowMass, zeroRow] using h.symm

/-- For a zero-mass signed row, total variation is its positive mass. -/
theorem tv_eq_positiveMass_of_rowMass_zero
    [Fintype Z] (e : Row Z) (hzero : rowMass e = 0) :
    tv e = ∑ z, max (e z) 0 := by
  classical
  have hpoint (z : Z) : max (e z) 0 = (|e z| + e z) / 2 := by
    by_cases hz : 0 ≤ e z
    · rw [max_eq_left hz, abs_of_nonneg hz]
      ring
    · have hz' : e z ≤ 0 := le_of_lt (lt_of_not_ge hz)
      rw [max_eq_right hz', abs_of_nonpos hz']
      ring
  calc
    tv e = (l1 e + rowMass e) / 2 := by rw [hzero]; simp [tv]
    _ = ∑ z, (|e z| + e z) / 2 := by
      rw [← Finset.sum_div]
      simp only [l1, rowMass, Finset.sum_add_distrib]
    _ = ∑ z, max (e z) 0 := by
      apply Finset.sum_congr rfl
      intro z _
      exact (hpoint z).symm

/-- Every fine fiber has equal positive and negative mass in a balanced row.
These common masses are the denominators in the paper's transport formula. -/
theorem blockBalanced_fiber_positive_eq_negative
    [Fintype Z] [Fintype X] [DecidableEq X]
    (f : ReachedLens Z X) (e : Row Z)
    (he : BlockBalanced f e) (x : X) :
    (∑ z, if x = f.map z then max (e z) 0 else 0) =
      ∑ z, if x = f.map z then max (-e z) 0 else 0 := by
  classical
  have hpoint (z : Z) : e z = max (e z) 0 - max (-e z) 0 := by
    by_cases hz : 0 ≤ e z
    · rw [max_eq_left hz, max_eq_right (neg_nonpos.mpr hz)]
      ring
    · have hz' : e z ≤ 0 := le_of_lt (lt_of_not_ge hz)
      rw [max_eq_right hz', max_eq_left (neg_nonneg.mpr hz')]
      ring
  have hsum : (∑ z, if x = f.map z then e z else 0) = 0 := by
    have hx := congrFun he x
    simpa [BlockBalanced, rowMul, ReachedLens.qKernel, zeroRow,
      mul_ite] using hx
  apply sub_eq_zero.mp
  calc
    (∑ z, if x = f.map z then max (e z) 0 else 0) -
        (∑ z, if x = f.map z then max (-e z) 0 else 0)
      = ∑ z, (if x = f.map z then e z else 0) := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro z _
          by_cases hz : x = f.map z
          · simp only [if_pos hz]
            exact (hpoint z).symm
          · simp [hz]
    _ = 0 := hsum

namespace ReachedTower

variable {Z : Type u} {X : Type v} {Y : Type w}
variable [Fintype Z] [Fintype X] [Fintype Y]
variable [DecidableEq Z] [DecidableEq X] [DecidableEq Y]

/-- Incoming prototype-error kernel `A(Π_f-I)`. -/
def prototypeErrorKernel
    (T : ReachedTower Z X Y)
    (A : StochasticKernel Z Z)
    (Uf : BlockLift Z X T.fine) : Kernel Z Z :=
  kernelComp A.val
    (subKernel (reconstructionProjection T.fine Uf)
      (identityKernel : Kernel Z Z))

/-- Prototype error is invisible under the immediate fine readout. -/
theorem prototypeError_readout_zero
    (T : ReachedTower Z X Y)
    (A : StochasticKernel Z Z)
    (Uf : BlockLift Z X T.fine) :
    kernelComp (T.prototypeErrorKernel A Uf) T.fine.qKernel =
      zeroKernel Z X := by
  unfold prototypeErrorKernel
  rw [kernelComp_assoc]
  rw [kernelComp_left_sub]
  rw [reconstructionProjection.preserves_readout]
  rw [identity_kernelComp]
  simp

/-- Every incoming prototype-error row has zero signed mass in every fine
fiber. This is the exact block-balance theorem. -/
theorem prototypeError_blockBalanced
    (T : ReachedTower Z X Y)
    (A : StochasticKernel Z Z)
    (Uf : BlockLift Z X T.fine)
    (z : Z) :
    BlockBalanced T.fine ((T.prototypeErrorKernel A Uf) z) := by
  unfold BlockBalanced
  have h := congrFun (T.prototypeError_readout_zero A Uf) z
  simpa [kernelComp, rowMul, zeroKernel, zeroRow] using h

/-- The route-difference kernel is the prototype error followed by the
remaining downstream readout. -/
theorem routeDifference_eq_prototypeError_action
    (T : ReachedTower Z X Y)
    (A B : StochasticKernel Z Z)
    (Uf : BlockLift Z X T.fine) :
    T.routeDifference A B Uf =
      kernelComp (T.prototypeErrorKernel A Uf)
        (kernelComp B.val T.composite.qKernel) := by
  rw [T.routeDifference_closed_form A B Uf]
  simp [closedFormDifference, prototypeErrorKernel, kernelComp_assoc]

/-- DLC-T3A: the structural block-balance part of the theorem family. -/
theorem DLC_T3A_prototype_error_block_balance
    (T : ReachedTower Z X Y)
    (A : StochasticKernel Z Z)
    (Uf : BlockLift Z X T.fine) :
    ∀ z, BlockBalanced T.fine ((T.prototypeErrorKernel A Uf) z) :=
  T.prototypeError_blockBalanced A Uf

/-- Stable release name for DLC-T3A. -/
theorem DLC_T3A_exact_block_balance
    (T : ReachedTower Z X Y)
    (A : StochasticKernel Z Z)
    (Uf : BlockLift Z X T.fine) :
    ∀ z, BlockBalanced T.fine ((T.prototypeErrorKernel A Uf) z) :=
  T.prototypeError_blockBalanced A Uf

/-- Kernel-level compatibility name used by validators and downstream phases. -/
theorem prototypeErrorKernel_blockBalanced
    (T : ReachedTower Z X Y)
    (A : StochasticKernel Z Z)
    (Uf : BlockLift Z X T.fine) :
    ∀ z, BlockBalanced T.fine ((T.prototypeErrorKernel A Uf) z) :=
  T.prototypeError_blockBalanced A Uf

end ReachedTower

/-- One nonnegative same-fiber Dirac-difference term. -/
structure FiberDifferenceTerm
    {Z : Type u} {X : Type v}
    (f : ReachedLens Z X) where
  weight : Rat
  weight_nonnegative : 0 ≤ weight
  left : Z
  right : Z
  sameFiber : f.map left = f.map right

namespace FiberDifferenceTerm

/-- Signed row carried by one weighted same-fiber pair. -/
def row {Z : Type u} {X : Type v} [DecidableEq Z]
    {f : ReachedLens Z X} (t : FiberDifferenceTerm f) : Row Z :=
  scaleRow t.weight (subRow (dirac t.left) (dirac t.right))

end FiberDifferenceTerm

/-- Sum of a finite list of same-fiber difference terms. -/
def sumFiberTerms {Z : Type u} {X : Type v} [DecidableEq Z]
    {f : ReachedLens Z X} : List (FiberDifferenceTerm f) → Row Z
  | [] => zeroRow Z
  | t :: ts => addRow t.row (sumFiberTerms ts)

/-- Total nonnegative transport weight of a term list. -/
def fiberWeightSum {Z : Type u} {X : Type v}
    {f : ReachedLens Z X} : List (FiberDifferenceTerm f) → Rat
  | [] => 0
  | t :: ts => t.weight + fiberWeightSum ts

/-- Proof-carrying exact within-fiber transport decomposition. The finite
mathematical theorem proved in the dossier constructs one for every
block-balanced rational row. -/
structure FiberTransportDecomposition
    {Z : Type u} {X : Type v}
    [Fintype Z] [DecidableEq Z]
    (f : ReachedLens Z X) (e : Row Z) where
  terms : List (FiberDifferenceTerm f)
  reconstruct : sumFiberTerms terms = e
  weight_exact : fiberWeightSum terms = tv e

/-- The finite completeness proposition isolated by the Lean API. The project
proof dossier and exact evaluators construct the certificate by matching the
positive and negative mass inside each fiber. -/
def TransportComplete
    {Z : Type u} {X : Type v}
    [Fintype Z] [Fintype X] [DecidableEq Z] [DecidableEq X]
    (f : ReachedLens Z X) : Prop :=
  ∀ e, BlockBalanced f e → Nonempty (FiberTransportDecomposition f e)

end LadderCompose
