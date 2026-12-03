import QuantitativeClosures.Completion.Unbounded.SecondMoment

noncomputable section
namespace QuantitativeClosures.Completion.Unbounded
set_option autoImplicit false
set_option maxHeartbeats 1000000
open MeasureTheory
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem scalarVectorValue_inverse_preimage (B : H →L[ℂ] H) (hi : Function.Injective B)
    (hp : B.IsPositive) (hn : ‖B‖ ≤ 1) (f : H)
    (hr : Integrable (fun x : spectrum ℝ B => (spectralRate x.1)^2) (boundedVectorMeasure B hp.isSelfAdjoint f)) :
    B (scalarVectorValue B hp.isSelfAdjoint f (fun x : spectrum ℝ B => x.1⁻¹)
      (inverse_memLp_of_rate_square B hi hp hn f hr)) = f := by
  let ha := inverse_memLp_of_rate_square B hi hp hn f hr
  have hprod : (fun x : spectrum ℝ B => (spectrumCoordinate B) x*x.1⁻¹)
      =ᵐ[boundedVectorMeasure B hp.isSelfAdjoint f] (fun _ => 1) := by
    filter_upwards [boundedVectorMeasure_ae_nonzero B hi hp hn f] with x hx
    exact mul_inv_cancel₀ hx
  have hpa : MemLp (fun x : spectrum ℝ B => (spectrumCoordinate B) x*x.1⁻¹) 2
      (boundedVectorMeasure B hp.isSelfAdjoint f) := (memLp_const (1 : ℝ)).ae_eq hprod.symm
  have heq := scalarVectorValue_continuous_mul B hp.isSelfAdjoint f (spectrumCoordinate B) _ ha hpa
  rw [show (cfcHom hp.isSelfAdjoint) (spectrumCoordinate B) = B from cfcHom_id hp.isSelfAdjoint] at heq
  rw [heq, scalarVectorValue_congr B hp.isSelfAdjoint f _ (fun _ => 1) hpa (memLp_const (1 : ℝ)) hprod]
  have he := scalarVectorValue_continuous B hp.isSelfAdjoint f 1 (memLp_const (1 : ℝ))
  simpa only [map_one, ContinuousLinearMap.one_apply] using he

theorem original_rate_memLp (L : H →ₗ.[ℂ] H) (hL : IsSelfAdjoint L)
    (hp : Positive L) (f : L.domain) :
    MemLp (fun x : spectrum ℝ (resolvent L hL hp) => spectralRate x.1) 2
      (boundedVectorMeasure (resolvent L hL hp) (resolvent_selfAdjoint L hL hp) f) := by
  apply (memLp_two_iff_integrable_sq
    (spectralRate_measurable.comp measurable_subtype_coe).aestronglyMeasurable).mpr
  have hr := (original_second_moment L hL hp f).1
  change Integrable (fun r : ℝ => r^2) ((boundedVectorMeasure (resolvent L hL hp)
    (resolvent_selfAdjoint L hL hp) f).map (spectralRate ∘ Subtype.val)) at hr
  exact (integrable_map_measure
    (show AEStronglyMeasurable (fun r : ℝ => r^2) _ from (measurable_id.pow_const 2).aestronglyMeasurable)
    (spectralRate_measurable.comp measurable_subtype_coe).aemeasurable).mp hr

/-- The scalar L2 rate value is the action of the original, possibly unbounded graph. -/
theorem original_generator_scalarValue (L : H →ₗ.[ℂ] H) (hL : IsSelfAdjoint L)
    (hp : Positive L) (f : L.domain) :
    scalarVectorValue (resolvent L hL hp) (resolvent_selfAdjoint L hL hp) f
      (fun x : spectrum ℝ (resolvent L hL hp) => spectralRate x.1) (original_rate_memLp L hL hp f) = L f := by
  let B := resolvent L hL hp
  let hl := original_rate_memLp L hL hp f
  have hr := (memLp_two_iff_integrable_sq
    (spectralRate_measurable.comp measurable_subtype_coe).aestronglyMeasurable).mp hl
  let ha := inverse_memLp_of_rate_square B (resolvent_injective L hL hp)
    (resolvent_positive L hL hp) (resolvent_contraction L hL hp) f hr
  have hsum : (fun x : spectrum ℝ B => x.1⁻¹) =ᵐ[boundedVectorMeasure B (resolvent_selfAdjoint L hL hp) f]
      ((fun x : spectrum ℝ B => spectralRate x.1)+(fun _ => 1)) := by
    filter_upwards [boundedVectorMeasure_ae_nonzero B (resolvent_injective L hL hp)
      (resolvent_positive L hL hp) (resolvent_contraction L hL hp) (f : H)] with x hx
    simp only [Pi.add_apply, spectralRate, if_neg hx, sub_add_cancel]
  have hvalue := scalarVectorValue_congr B (resolvent_selfAdjoint L hL hp) f _ _ ha
    (hl.add (memLp_const (1 : ℝ))) hsum
  rw [scalarVectorValue_add B (resolvent_selfAdjoint L hL hp) f _ _ hl (memLp_const (1 : ℝ))] at hvalue
  have hone := scalarVectorValue_continuous B (resolvent_selfAdjoint L hL hp) f 1 (memLp_const (1 : ℝ))
  simp only [map_one, ContinuousLinearMap.one_apply] at hone
  change scalarVectorValue B (resolvent_selfAdjoint L hL hp) f (fun _ => 1) (memLp_const (1 : ℝ)) = (f : H) at hone
  rw [hone] at hvalue
  have hg := scalarVectorValue_inverse_preimage B (resolvent_injective L hL hp)
    (resolvent_positive L hL hp) (resolvent_contraction L hL hp) f hr
  have he := (resolvent_injective L hL hp) (hg.trans (resolvent_shift L hL hp f).symm)
  rw [hvalue] at he
  exact add_right_cancel (he.trans (add_comm _ _))

end QuantitativeClosures.Completion.Unbounded
