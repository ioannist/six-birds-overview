import QuantitativeClosures.Completion.Unbounded.BinaryPhysicalDynamics
noncomputable section
namespace QuantitativeClosures.Completion.Unbounded.BinaryProduct
open QuantitativeClosures.FourState QuantitativeClosures.Completion MeasureTheory
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem L2operator_isPositive (r s : ℝ) (hr : 0≤r) (hs : 0≤s) : (L2operator r s).IsPositive := by
  apply ContinuousLinearMap.isPositive_def'.mpr
  refine ⟨L2operator_selfAdjoint r s,?_⟩
  intro f
  obtain ⟨v,rfl⟩ := observable_surjective f
  change 0 ≤ inner ℝ (L2operator r s (FourStateProbability.observable v)) (FourStateProbability.observable v)
  rw [L2operator_action,FourStateProbability.observable_inner,walsh_action]
  conv_rhs => arg 2; rw [← reconstruct v]
  rw [inner_synth]
  simp [Fin.sum_univ_succ]
  have h0 := sq_nonneg (coeff v 0)
  have h1 := mul_nonneg hr (sq_nonneg (coeff v 1))
  have h2 := mul_nonneg hs (sq_nonneg (coeff v 2))
  have h3 := mul_nonneg (mul_nonneg hr hs) (sq_nonneg (coeff v 3))
  nlinarith

theorem physicalOperator_isPositive (r s : ℝ) (hr : 0≤r) (hs : 0≤s) : (physicalOperator r s).IsPositive := by
  have hp := L2operator_isPositive r s hr hs
  apply ContinuousLinearMap.isPositive_def'.mpr
  refine ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr ?_,?_⟩
  · intro f g
    change inner ℝ (physicalOperator r s f:(Fin 4) →₂[FourStateProbability.μ] ℝ) (g:(Fin 4) →₂[FourStateProbability.μ] ℝ)=
      inner ℝ (f:(Fin 4) →₂[FourStateProbability.μ] ℝ) (physicalOperator r s g:(Fin 4) →₂[FourStateProbability.μ] ℝ)
    rw [physicalOperator_restriction,physicalOperator_restriction]
    exact hp.isSelfAdjoint.isSymmetric _ _
  · intro f
    change 0 ≤ inner ℝ (physicalOperator r s f:(Fin 4) →₂[FourStateProbability.μ] ℝ) (f:(Fin 4) →₂[FourStateProbability.μ] ℝ)
    rw [physicalOperator_restriction]
    exact hp.re_inner_nonneg_left _

theorem retainedUnit_eigenvector (r s : ℝ) : physicalOperator r s retainedUnit=r • retainedUnit := by
  apply Subtype.ext
  rw [physicalOperator_restriction,retainedUnit_original,L2operator_action]
  change FourStateProbability.observable (action r s x)=r •
    (retainedUnit:(Fin 4) →₂[FourStateProbability.μ] ℝ)
  rw [retainedUnit_original]
  change FourStateProbability.observableLinear (action r s x)=r • FourStateProbability.observableLinear x
  rw [← FourStateProbability.observableLinear.map_smul]
  congr 1
  rw [walsh_action]
  funext i
  fin_cases i <;> norm_num [synth,coeff,FourState.inner,one,x,y,z,Fin.sum_univ_succ,
    Matrix.cons_val_two,Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail]
end QuantitativeClosures.Completion.Unbounded.BinaryProduct
