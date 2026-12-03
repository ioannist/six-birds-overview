import QuantitativeClosures.Completion.Unbounded.RateProjection

noncomputable section
namespace QuantitativeClosures.Completion.Unbounded
set_option autoImplicit false
set_option maxHeartbeats 0
open MeasureTheory
open scoped NNReal
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem rateProjection_commute_resolvent (B : H →L[ℂ] H) (hB : IsSelfAdjoint B)
    (A : Set ℝ) (hA : MeasurableSet A) : Commute (rateProjection B hB A hA) B := by
  have he := realBorelOperator_commute_continuous B hB (rateIndicator B A)
    (rateIndicator_measurable B A hA) 1 zero_le_one (rateIndicator_bound B A) (spectrumCoordinate B)
  have hid : (cfcHom hB) (spectrumCoordinate B) = B := cfcHom_id hB
  rwa [hid] at he

theorem rateProjection_commute_heat (B : H →L[ℂ] H) (hp : B.IsPositive) (hn : ‖B‖ ≤ 1)
    (A : Set ℝ) (hA : MeasurableSet A) (t : ℝ≥0) :
    Commute (rateProjection B hp.isSelfAdjoint A hA) (heatOperator B t) := by
  by_cases ht : t = 0
  · rw [ht, heatOperator_zero]
    exact Commute.one_right _
  have he := realBorelOperator_commute_continuous B hp.isSelfAdjoint (rateIndicator B A)
    (rateIndicator_measurable B A hA) 1 zero_le_one (rateIndicator_bound B A)
    (heatSpectrumMap B hp hn t ht)
  have hh : (cfcHom hp.isSelfAdjoint) (heatSpectrumMap B hp hn t ht) = heatOperator B t := by
    simp only [heatOperator, if_neg ht]
    exact (cfc_apply (heatProfile (t : ℝ)) B hp.isSelfAdjoint
      (heatOperator_continuous_profile B hp hn ht)).symm
  rwa [hh] at he

/-- Bounded commutation returns to BOTH the domain and value of the actual
unbounded graph. Domain membership is derived from Ran B. -/
theorem commute_generator_domain_return (B : H →L[ℂ] H) (hi : Function.Injective B)
    (R : H →L[ℂ] H) (hc : Commute R B) (f : (generatorOf B hi).domain) :
    ∃ hf : R (f : H) ∈ (generatorOf B hi).domain,
      generatorOf B hi ⟨R (f : H), hf⟩ = R (generatorOf B hi f) := by
  rcases f with ⟨f, hf⟩
  change f ∈ B.range at hf
  rcases hf with ⟨g, rfl⟩
  have he : R (B g) = B (R g) := congrArg (fun T : H →L[ℂ] H => T g) hc.eq
  have hr : R (B g) ∈ (generatorOf B hi).domain := by
    rw [he]
    exact LinearMap.mem_range.mpr ⟨R g, rfl⟩
  refine ⟨hr, ?_⟩
  change generatorOf B hi ⟨R (B g), hr⟩ =
    R (generatorOf B hi ⟨B g, LinearMap.mem_range.mpr ⟨g, rfl⟩⟩)
  have hsub : (⟨R (B g), hr⟩ : (generatorOf B hi).domain) =
      ⟨B (R g), LinearMap.mem_range.mpr ⟨R g, rfl⟩⟩ := Subtype.ext he
  rw [hsub, generatorOf_apply, generatorOf_apply, map_sub, he]

/-- Actual original-generator domain preservation and commutation for the
constructed rate-set orthogonal projection. -/
theorem original_rateProjection_domain_return (L : H →ₗ.[ℂ] H) (hL : IsSelfAdjoint L)
    (hp : Positive L) (A : Set ℝ) (hA : MeasurableSet A) (f : L.domain) :
    ∃ hf : rateProjection (resolvent L hL hp) (resolvent_selfAdjoint L hL hp) A hA (f : H) ∈ L.domain,
      L ⟨rateProjection (resolvent L hL hp) (resolvent_selfAdjoint L hL hp) A hA (f : H), hf⟩ =
        rateProjection (resolvent L hL hp) (resolvent_selfAdjoint L hL hp) A hA (L f) := by
  have he := commute_generator_domain_return (resolvent L hL hp) (resolvent_injective L hL hp)
    (rateProjection (resolvent L hL hp) (resolvent_selfAdjoint L hL hp) A hA)
    (rateProjection_commute_resolvent _ _ A hA)
  rw [generatorOf_resolvent L hL hp] at he
  exact he f

end QuantitativeClosures.Completion.Unbounded
