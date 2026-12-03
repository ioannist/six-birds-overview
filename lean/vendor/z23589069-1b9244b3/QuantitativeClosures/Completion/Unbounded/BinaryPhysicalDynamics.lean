import QuantitativeClosures.Completion.Unbounded.BinaryPhysicalRestriction
noncomputable section
namespace QuantitativeClosures.Completion.Unbounded.BinaryProduct
open QuantitativeClosures.FourState QuantitativeClosures.Completion MeasureTheory
open scoped NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000

def physicalSemigroup (a b : ℝ) : RealStrongSemigroup FourStateProbability.physicalL2 :=
  realCarrierSemigroup (semigroup a b) FourStateProbability.physicalL2
    (fun t f hf => L2operator_physical_invariant (decay a t) (decay b t) f hf)

theorem physicalSemigroup_operator (a b : ℝ) (t : ℝ≥0) :
    (physicalSemigroup a b).operators t=physicalOperator (decay a t) (decay b t) := by
  apply ContinuousLinearMap.ext
  intro f
  apply Subtype.ext
  exact (physicalOperator_restriction _ _ f).symm

theorem physicalSemigroup_norm (a b : ℝ) (ha : 0≤a) (hab : a≤b) (t : ℝ≥0) :
    ‖(physicalSemigroup a b).operators t‖=Real.exp (-a*(t:ℝ)) := by
  rw [physicalSemigroup_operator]
  apply physicalOperator_norm
  · exact (Real.exp_pos _).le
  · exact (Real.exp_pos _).le
  · apply Real.exp_le_exp.mpr
    simpa only [neg_mul] using neg_le_neg (mul_le_mul_of_nonneg_right hab t.property)
  · exact (decay_unit_interval b (ha.trans hab) t).2

/-- Actual retained norm-one character in the original centered probability L2. -/
def retainedUnit : FourStateProbability.physicalL2 :=
  FourStateProbability.centeredL2Equiv ⟨FourStateHilbert.coefficients x,by
    norm_num [FourStateHilbert.coefficients,coeff,FourState.inner,one,x,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail]⟩

theorem retainedUnit_original : (retainedUnit:(Fin 4) →₂[FourStateProbability.μ] ℝ)=
    FourStateProbability.observable x := by
  change FourStateProbability.observable (FourStateHilbert.synthesis (FourStateHilbert.coefficients x))=_
  rw [FourStateHilbert.synthesis_coefficients]

theorem retainedUnit_norm : ‖retainedUnit‖=1 := by
  change ‖(retainedUnit:(Fin 4) →₂[FourStateProbability.μ] ℝ)‖=1
  rw [retainedUnit_original,FourStateProbability.observable_norm]
  change Real.sqrt (normSq x)=1
  rw [x_unit]
  norm_num

theorem retainedUnit_lens : FourStateProbability.physicalP retainedUnit=retainedUnit := by
  change FourStateProbability.transport FourStateHilbert.centeredP retainedUnit=retainedUnit
  apply Subtype.ext
  change FourStateProbability.centeredEmbedding
    (FourStateHilbert.centeredP (FourStateProbability.centeredL2Equiv.symm retainedUnit))=_
  rw [← FourStateProbability.expectation_centered_intertwining]
  have he : FourStateProbability.centeredEmbedding (FourStateProbability.centeredL2Equiv.symm retainedUnit)=
      (retainedUnit:(Fin 4) →₂[FourStateProbability.μ] ℝ) :=
    congrArg (fun f : FourStateProbability.physicalL2 => (f:(Fin 4) →₂[FourStateProbability.μ] ℝ))
      (FourStateProbability.centeredL2Equiv.apply_symm_apply retainedUnit)
  rw [he,retainedUnit_original,FourStateProbability.expectationL2_observable]
  congr 1
  funext i
  fin_cases i <;> norm_num [lensExpectation,synth,coeff,FourState.inner,one,x,y,z,Fin.sum_univ_succ,
    Matrix.cons_val_two,Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail]

theorem retainedUnit_correlation (a b : ℝ) (t : ℝ≥0) :
    inner ℝ retainedUnit ((physicalSemigroup a b).operators t retainedUnit)=Real.exp (-a*(t:ℝ)) := by
  change inner ℝ (retainedUnit:(Fin 4) →₂[FourStateProbability.μ] ℝ)
    (((physicalSemigroup a b).operators t retainedUnit):(Fin 4) →₂[FourStateProbability.μ] ℝ)=_
  rw [physicalSemigroup_operator,physicalOperator_restriction,retainedUnit_original,L2operator_action,
    FourStateProbability.observable_inner,walsh_action]
  norm_num [FourState.inner,synth,coeff,one,x,y,z,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail]
  unfold decay
  simp only [neg_mul]
  ring
end QuantitativeClosures.Completion.Unbounded.BinaryProduct
