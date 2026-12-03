import QuantitativeClosures.Completion.FourStateProbability
noncomputable section
namespace QuantitativeClosures.Completion.Unbounded.BinaryProduct
open QuantitativeClosures.FourState
open QuantitativeClosures.Completion
open MeasureTheory
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- Independent binary product kernel: its fourth coefficient is r*s, not N's dmax. -/
def kernel (r s : ℝ) (i j : Fin 4) : ℝ := (1+r*x i*x j)*(1+s*y i*y j)/4

theorem entry_nonnegative (r s : ℝ) (hr : r∈Set.Icc 0 1) (hs : s∈Set.Icc 0 1)
    (i j : Fin 4) : 0≤kernel r s i j := by
  have hx : 0≤1+r*x i*x j := by
    fin_cases i <;> fin_cases j <;> norm_num [x] <;> linarith [hr.1,hr.2]
  have hy : 0≤1+s*y i*y j := by
    fin_cases i <;> fin_cases j <;> norm_num [y] <;> linarith [hs.1,hs.2]
  exact div_nonneg (mul_nonneg hx hy) (by norm_num)

theorem row_sum (r s : ℝ) (i : Fin 4) : ∑ j, kernel r s i j=1 := by
  fin_cases i <;> simp [kernel,x,y,Fin.sum_univ_succ] <;> ring

theorem symmetric (r s : ℝ) (i j : Fin 4) : kernel r s i j=kernel r s j i := by
  unfold kernel; ring

def action (r s : ℝ) (f : Vec) : Vec := fun i => ∑ j, kernel r s i j*f j

def linear (r s : ℝ) : Vec →ₗ[ℝ] Vec where
  toFun := action r s
  map_add' f g := by funext i; simp [action,mul_add,Finset.sum_add_distrib]
  map_smul' a f := by funext i; simp [action,Finset.mul_sum,mul_left_comm]

theorem walsh_action (r s : ℝ) (f : Vec) :
    action r s f=synth ![coeff f 0,r*coeff f 1,s*coeff f 2,r*s*coeff f 3] := by
  funext i
  fin_cases i <;> simp [action,kernel,coeff,FourState.inner,synth,one,x,y,z,Fin.sum_univ_succ] <;> ring

theorem coefficients_action (r s : ℝ) (f : Vec) :
    coeff (action r s f)=![coeff f 0,r*coeff f 1,s*coeff f 2,r*s*coeff f 3] := by
  rw [walsh_action,coeff_synth]

theorem action_one (r s : ℝ) : action r s one=one := by
  funext i
  simpa [action,one] using row_sum r s i

theorem action_positive (r s : ℝ) (hr : r∈Set.Icc 0 1) (hs : s∈Set.Icc 0 1)
    (f : Vec) (hf : ∀ i,0≤f i) : ∀ i,0≤action r s f i := by
  intro i
  exact Finset.sum_nonneg (fun j _ => mul_nonneg (entry_nonnegative r s hr hs i j) (hf j))

theorem action_mean (r s : ℝ) (f : Vec) :
    ∫ i, action r s f i ∂FourStateProbability.μ=∫ i, f i ∂FourStateProbability.μ := by
  rw [FourStateProbability.mean_coefficient,FourStateProbability.mean_coefficient,coefficients_action]
  rfl

theorem action_composition (r s u v : ℝ) (f : Vec) :
    action r s (action u v f)=action (r*u) (s*v) f := by
  rw [walsh_action,coefficients_action,walsh_action]
  congr 1
  funext i
  fin_cases i <;> simp <;> ring

def L2operator (r s : ℝ) : ((Fin 4) →₂[FourStateProbability.μ] ℝ) →L[ℝ]
    ((Fin 4) →₂[FourStateProbability.μ] ℝ) :=
  FourStateProbability.walshL2.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((FourStateHilbert.lift (linear r s)).comp
      FourStateProbability.walshL2.symm.toContinuousLinearEquiv.toContinuousLinearMap)

/-- Actual native probability L2 kernel action via the earned Walsh isometry. -/
theorem L2operator_action (r s : ℝ) (f : Vec) :
    L2operator r s (FourStateProbability.observable f)=FourStateProbability.observable (action r s f) := by
  change FourStateProbability.walshL2 (FourStateHilbert.lift (linear r s)
    (FourStateProbability.walshL2.symm (FourStateProbability.observable f)))=_
  have hf := FourStateProbability.walshL2_symm_observable f
  rw [hf,FourStateHilbert.lift_apply,FourStateHilbert.synthesis_coefficients]
  change FourStateProbability.observable (FourStateHilbert.synthesis (FourStateHilbert.coefficients (action r s f)))=_
  rw [FourStateHilbert.synthesis_coefficients]
end QuantitativeClosures.Completion.Unbounded.BinaryProduct
