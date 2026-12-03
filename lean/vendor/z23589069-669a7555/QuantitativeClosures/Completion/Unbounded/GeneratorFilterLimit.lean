import QuantitativeClosures.Completion.Unbounded.GeneratorScalarDerivative
import QuantitativeClosures.Completion.Unbounded.GeneratorMomentReturn

noncomputable section
namespace QuantitativeClosures.Completion.Unbounded
set_option autoImplicit false
set_option maxHeartbeats 1000000
open MeasureTheory Filter Topology
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The full positive-time filter is controlled by the earned integrable second moment. -/
theorem heatQuotient_integral_error_tendsto (B : H →L[ℂ] H) (hi : Function.Injective B)
    (hp : B.IsPositive) (hn : ‖B‖ ≤ 1) (f : H)
    (hr : Integrable (fun x : spectrum ℝ B => (spectralRate x.1)^2) (boundedVectorMeasure B hp.isSelfAdjoint f)) :
    Tendsto (fun t : ℝ => ∫ x : spectrum ℝ B, (heatQuotient t x.1+spectralRate x.1)^2
      ∂boundedVectorMeasure B hp.isSelfAdjoint f) (𝓝[>] 0) (𝓝 0) := by
  have hm : ∀ t : ℝ, Measurable (fun x : spectrum ℝ B => (heatQuotient t x.1+spectralRate x.1)^2) := by
    intro t
    have hh : Measurable (heatProfile t) := by
      unfold heatProfile
      exact Measurable.ite (measurableSet_singleton 0)
        measurable_const (Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_inv.sub_const 1)))
    exact ((((hh.comp measurable_subtype_coe).sub_const 1).div_const t).add
      (spectralRate_measurable.comp measurable_subtype_coe)).pow_const 2
  have hb : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ᵐ x ∂boundedVectorMeasure B hp.isSelfAdjoint f,
      ‖(heatQuotient t x.1+spectralRate x.1)^2‖ ≤ (spectralRate x.1)^2 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    filter_upwards [boundedVectorMeasure_ae_nonzero B hi hp hn f] with x hx
    have he := heatQuotient_error_bound ht (resolvent_spectrum_bounds B hp hn x.property) hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ he.1 he.2 2
  have hl : ∀ᵐ x ∂boundedVectorMeasure B hp.isSelfAdjoint f,
      Tendsto (fun t : ℝ => (heatQuotient t x.1+spectralRate x.1)^2) (𝓝[>] 0) (𝓝 (0 : ℝ)) := by
    filter_upwards [boundedVectorMeasure_ae_nonzero B hi hp hn f] with x hx
    exact heatQuotient_error_square_tendsto x.1 hx
  simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence
    (fun x : spectrum ℝ B => (spectralRate x.1)^2)
    (Eventually.of_forall (fun t => (hm t).aestronglyMeasurable)) hb hr hl

end QuantitativeClosures.Completion.Unbounded
