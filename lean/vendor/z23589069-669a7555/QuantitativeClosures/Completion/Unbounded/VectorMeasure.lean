import QuantitativeClosures.Completion.Unbounded.RootCalculus
noncomputable section
namespace QuantitativeClosures.Completion.Unbounded
set_option autoImplicit false
open MeasureTheory
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Actual positive CFC vector functional on the compact bounded spectrum. -/
def vectorFunctional (B : H →L[ℂ] H) (hB : IsSelfAdjoint B) (f : H) :
    CompactlySupportedContinuousMap (spectrum ℝ B) ℝ →ₚ[ℝ] ℝ where
  toFun h := (inner ℂ f ((cfcHom hB) h.toContinuousMap f)).re
  map_add' h k := by
    have heq : (h+k).toContinuousMap=h.toContinuousMap+k.toContinuousMap := rfl
    rw [heq,map_add,ContinuousLinearMap.add_apply,inner_add_right,Complex.add_re]
  map_smul' r h := by
    have heq : (r • h).toContinuousMap=r • h.toContinuousMap := rfl
    rw [heq,map_smul,ContinuousLinearMap.smul_apply]
    change (inner ℂ f ((r:ℂ) • ((cfcHom hB) h.toContinuousMap f))).re=r*(inner ℂ f ((cfcHom hB) h.toContinuousMap f)).re
    simp only [inner_smul_right,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  monotone' := by
    intro h k hhk
    have hm : (cfcHom hB) h.toContinuousMap≤(cfcHom hB) k.toContinuousMap :=
      cfcHom_mono hB hhk
    have hp := (ContinuousLinearMap.nonneg_iff_isPositive _).mp (sub_nonneg.mpr hm)
    have hh := hp.re_inner_nonneg_right f
    change 0≤(inner ℂ f (((cfcHom hB) k.toContinuousMap-(cfcHom hB) h.toContinuousMap) f)).re at hh
    simp only [ContinuousLinearMap.sub_apply,inner_sub_right,Complex.sub_re] at hh
    exact sub_nonneg.mp hh

/-- A genuine regular finite Borel measure constructed by RMK, not an input
measure with a required correlation or energy identity. -/
def boundedVectorMeasure (B : H →L[ℂ] H) (hB : IsSelfAdjoint B) (f : H) :
    Measure (spectrum ℝ B) := RealRMK.rieszMeasure (vectorFunctional B hB f)

instance boundedVectorMeasure_finite (B : H →L[ℂ] H) (hB : IsSelfAdjoint B) (f : H) :
    IsFiniteMeasure (boundedVectorMeasure B hB f) :=
  inferInstanceAs (IsFiniteMeasure (RealRMK.rieszMeasure (vectorFunctional B hB f)))

instance boundedVectorMeasure_regular (B : H →L[ℂ] H) (hB : IsSelfAdjoint B) (f : H) :
    (boundedVectorMeasure B hB f).Regular :=
  inferInstanceAs ((RealRMK.rieszMeasure (vectorFunctional B hB f)).Regular)

theorem boundedVectorMeasure_integral (B : H →L[ℂ] H) (hB : IsSelfAdjoint B) (f : H)
    (h : ContinuousMap (spectrum ℝ B) ℝ) :
    ∫ x, h x ∂boundedVectorMeasure B hB f = (inner ℂ f ((cfcHom hB) h f)).re := by
  have hh := RealRMK.integral_rieszMeasure (vectorFunctional B hB f)
    (CompactlySupportedContinuousMap.continuousMapEquiv h)
  exact hh

theorem boundedVectorMeasure_mass (B : H →L[ℂ] H) (hB : IsSelfAdjoint B) (f : H) :
    (boundedVectorMeasure B hB f).real Set.univ=‖f‖^2 := by
  have hh := boundedVectorMeasure_integral B hB f (1 : ContinuousMap (spectrum ℝ B) ℝ)
  rw [map_one] at hh
  simp only [ContinuousMap.one_apply,ContinuousLinearMap.one_apply,integral_const,smul_eq_mul,mul_one] at hh
  change (boundedVectorMeasure B hB f).real Set.univ=RCLike.re (inner ℂ f f) at hh
  rwa [← norm_sq_eq_re_inner (𝕜:=ℂ)] at hh

end QuantitativeClosures.Completion.Unbounded
