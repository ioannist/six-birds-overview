import QuantitativeClosures.Completion.Unbounded.BinaryProductSemigroup
noncomputable section
namespace QuantitativeClosures.Completion.Unbounded.BinaryProduct
open QuantitativeClosures.FourState QuantitativeClosures.Completion
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- Ambient extension vanishes on constants; its restriction agrees with the actual Markov dynamics. -/
def centeredLinear (r s : ℝ) : Vec →ₗ[ℝ] Vec := linear r s-FourStateProbability.constantLinear

theorem centeredLinear_formula (r s : ℝ) (f : Vec) :
    centeredLinear r s f=synth ![0,r*coeff f 1,s*coeff f 2,r*s*coeff f 3] := by
  change action r s f-(FourStateProbability.expectationLinear-FourStateHilbert.projectionLinear) f=_
  rw [walsh_action]
  funext i
  simp [FourStateProbability.expectationLinear,FourStateHilbert.projectionLinear,lensExpectation,P,synth]
  ring

theorem centeredLinear_preserves (r s : ℝ) : FourStateHilbert.PreservesCenter (centeredLinear r s) := by
  intro f _
  rw [centeredLinear_formula,coeff_synth]
  rfl

def centeredOperator (r s : ℝ) : FourStateHilbert.centered →L[ℝ] FourStateHilbert.centered :=
  FourStateHilbert.restrict (centeredLinear r s) (centeredLinear_preserves r s)

theorem centeredLinear_exact_norm (r s : ℝ) (hr : 0≤r) (hs : 0≤s) (hsr : s≤r) (hs1 : s≤1) :
    ExactNorm (centeredLinear r s) r := by
  refine ⟨hr,?_,x,?_,x_unit,?_⟩
  · intro f
    rw [centeredLinear_formula,normSq_synth,parseval]
    simp [Fin.sum_univ_succ,mul_pow]
    have hss : s^2≤r^2 := by nlinarith
    have hrs : (r*s)^2≤r^2 := by
      have ht : 0≤r*s := mul_nonneg hr hs
      have ht1 : r*s≤r := by nlinarith
      nlinarith
    have h1 := mul_le_mul_of_nonneg_right hss (sq_nonneg (coeff f 2))
    have h2 := mul_le_mul_of_nonneg_right hrs (sq_nonneg (coeff f 3))
    have h0 := mul_nonneg (sq_nonneg r) (sq_nonneg (coeff f 0))
    nlinarith
  · norm_num [coeff,FourState.inner,one,x,Fin.sum_univ_succ]
  · rw [centeredLinear_formula,normSq_synth]
    norm_num [coeff,FourState.inner,one,x,y,z,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail]

theorem centeredOperator_norm (r s : ℝ) (hr : 0≤r) (hs : 0≤s) (hsr : s≤r) (hs1 : s≤1) :
    ‖centeredOperator r s‖=r :=
  FourStateHilbert.restrict_norm _ (centeredLinear_exact_norm r s hr hs hsr hs1)

/-- Actual centered physical probability L2 CLM, through the genuine uniform Walsh isometry. -/
def physicalOperator (r s : ℝ) := FourStateProbability.transport (centeredOperator r s)

theorem physicalOperator_norm (r s : ℝ) (hr : 0≤r) (hs : 0≤s) (hsr : s≤r) (hs1 : s≤1) :
    ‖physicalOperator r s‖=r := by
  rw [physicalOperator,FourStateProbability.transport_norm,centeredOperator_norm r s hr hs hsr hs1]
end QuantitativeClosures.Completion.Unbounded.BinaryProduct
