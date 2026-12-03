import QuantitativeClosures.Completion.Unbounded.BinaryPhysicalDynamics
noncomputable section
namespace QuantitativeClosures.Completion.Unbounded.BinaryProduct
open QuantitativeClosures.FourState QuantitativeClosures.Completion
set_option autoImplicit false
set_option maxHeartbeats 1000000

def differenceLinear (r s : ℝ) : Vec →ₗ[ℝ] Vec := centeredLinear r s-FourStateHilbert.projectionLinear

theorem differenceLinear_formula (r s : ℝ) (f : Vec) :
    differenceLinear r s f=synth ![0,(r-1)*coeff f 1,s*coeff f 2,r*s*coeff f 3] := by
  change centeredLinear r s f-FourStateHilbert.projectionLinear f=_
  rw [centeredLinear_formula]
  funext i
  simp [FourStateHilbert.projectionLinear,P,synth]
  ring

theorem difference_exact_norm (eta : ℝ) (he0 : 0≤eta) (he1 : eta≤1) :
    ExactNorm (differenceLinear (1-eta) eta) eta := by
  refine ⟨he0,?_,x,?_,x_unit,?_⟩
  · intro f
    rw [differenceLinear_formula,normSq_synth,parseval]
    simp [Fin.sum_univ_succ,mul_pow]
    have hq : 0≤(1-eta)*eta := mul_nonneg (sub_nonneg.mpr he1) he0
    have hq1 : (1-eta)*eta≤eta := by nlinarith
    have hs : ((1-eta)*eta)^2≤eta^2 := by nlinarith
    have hh := mul_le_mul_of_nonneg_right hs (sq_nonneg (coeff f 3))
    have h0 := mul_nonneg (sq_nonneg eta) (sq_nonneg (coeff f 0))
    nlinarith
  · norm_num [coeff,FourState.inner,one,x,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail]
  · rw [differenceLinear_formula,normSq_synth]
    norm_num [coeff,FourState.inner,one,x,y,z,Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail]

theorem physicalOperator_closure_exact (eta : ℝ) (he0 : 0≤eta) (he1 : eta≤1) :
    ‖physicalOperator (1-eta) eta-FourStateProbability.physicalP‖=eta := by
  have hPres : FourStateHilbert.PreservesCenter (differenceLinear (1-eta) eta) :=
    FourStateHilbert.sub_center (centeredLinear_preserves _ _) FourStateHilbert.projection_center
  have he : centeredOperator (1-eta) eta-FourStateHilbert.centeredP=
      FourStateHilbert.restrict (differenceLinear (1-eta) eta) hPres := by
    apply ContinuousLinearMap.ext
    intro f
    apply Subtype.ext
    change FourStateHilbert.coefficients (centeredLinear (1-eta) eta (FourStateHilbert.synthesis f.val))-
      FourStateHilbert.coefficients (FourStateHilbert.projectionLinear (FourStateHilbert.synthesis f.val))=
      FourStateHilbert.coefficients (differenceLinear (1-eta) eta (FourStateHilbert.synthesis f.val))
    exact (FourStateHilbert.coefficients.map_sub _ _).symm
  rw [physicalOperator,← FourStateProbability.transport_sub,FourStateProbability.transport_norm,he]
  exact FourStateHilbert.restrict_norm hPres (difference_exact_norm eta he0 he1)
end QuantitativeClosures.Completion.Unbounded.BinaryProduct
