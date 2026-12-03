import QuantitativeClosures.Completion.Unbounded.RateProjection
import QuantitativeClosures.Completion.Unbounded.GraphReturn

noncomputable section
namespace QuantitativeClosures.Completion.Unbounded
set_option autoImplicit false
set_option maxHeartbeats 1000000
open MeasureTheory
open scoped ENNReal
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Evaluation agrees with continuous CFC on the actual scalar quotient. -/
theorem scalarVectorValue_continuous (B : H →L[ℂ] H) (hB : IsSelfAdjoint B) (f : H)
    (u : C(spectrum ℝ B, ℝ)) (hu : MemLp u 2 (boundedVectorMeasure B hB f)) :
    scalarVectorValue B hB f u hu = (cfcHom hB) u f := by
  have he : hu.toLp u = continuousScalarMap B hB f u := by
    apply Lp.ext
    exact hu.coeFn_toLp.trans (u.coeFn_toLp (p := 2) (𝕜 := ℝ) _).symm
  rw [scalarVectorValue, he, scalarVectorExtension_continuous]

theorem scalarVectorValue_congr (B : H →L[ℂ] H) (hB : IsSelfAdjoint B) (f : H)
    (u v : spectrum ℝ B → ℝ) (hu : MemLp u 2 (boundedVectorMeasure B hB f))
    (hv : MemLp v 2 (boundedVectorMeasure B hB f)) (he : u =ᵐ[boundedVectorMeasure B hB f] v) :
    scalarVectorValue B hB f u hu = scalarVectorValue B hB f v hv := by
  unfold scalarVectorValue
  congr 1
  apply Lp.ext
  exact hu.coeFn_toLp.trans (he.trans hv.coeFn_toLp.symm)

theorem scalarVectorValue_continuous_mul (B : H →L[ℂ] H) (hB : IsSelfAdjoint B)
    (f : H) (u : C(spectrum ℝ B, ℝ)) (v : spectrum ℝ B → ℝ)
    (hv : MemLp v 2 (boundedVectorMeasure B hB f))
    (huv : MemLp (fun x => u x*v x) 2 (boundedVectorMeasure B hB f)) :
    (cfcHom hB) u (scalarVectorValue B hB f v hv) =
      scalarVectorValue B hB f (fun x => u x*v x) huv := by
  rw [scalarVectorValue, continuousVector_scalar_intertwine,
    scalarL2Multiplier_toLp _ u u.continuous.measurable ‖u‖ (norm_nonneg u)
      (fun x => u.norm_coe_le_norm x) v hv huv]
  rfl

/-- Actual coordinate-squared weighting is earned before a second-moment change of measure. -/
theorem boundedVectorMeasure_resolvent_weight (B : H →L[ℂ] H) (hB : IsSelfAdjoint B) (g : H) :
    boundedVectorMeasure B hB (B g) = continuousWeightedMeasure B hB g (spectrumCoordinate B) := by
  have he := boundedVectorMeasure_continuous_weight B hB g (spectrumCoordinate B)
  rw [show (cfcHom hB) (spectrumCoordinate B) = B from cfcHom_id hB] at he
  exact he

/-- The zero atom is essential to cancel x squared against the actual rate squared. -/
theorem rate_square_cancel (B : H →L[ℂ] H) (hi : Function.Injective B)
    (hp : B.IsPositive) (hn : ‖B‖ ≤ 1) (g : H) :
    (fun x : spectrum ℝ B => (ENNReal.ofReal (x.1^2)).toReal • (spectralRate x.1)^2)
      =ᵐ[boundedVectorMeasure B hp.isSelfAdjoint g] (fun x => (1-x.1)^2) := by
  filter_upwards [boundedVectorMeasure_ae_nonzero B hi hp hn g] with x hx
  rw [ENNReal.toReal_ofReal (sq_nonneg x.1), smul_eq_mul]
  simp only [spectralRate, if_neg hx]
  field_simp

theorem resolvent_rate_square_integrable (B : H →L[ℂ] H) (hi : Function.Injective B)
    (hp : B.IsPositive) (hn : ‖B‖ ≤ 1) (g : H) :
    Integrable (fun x : spectrum ℝ B => (spectralRate x.1)^2)
      (boundedVectorMeasure B hp.isSelfAdjoint (B g)) := by
  rw [boundedVectorMeasure_resolvent_weight]
  unfold continuousWeightedMeasure
  apply (integrable_withDensity_iff (measurable_subtype_coe.pow_const 2).ennreal_ofReal
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))).mpr
  have hc : Integrable (fun x : spectrum ℝ B => (1-x.1)^2) (boundedVectorMeasure B hp.isSelfAdjoint g) :=
    ((continuous_const.sub continuous_subtype_val).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  apply hc.congr
  simpa only [smul_eq_mul, mul_comm] using (rate_square_cancel B hi hp hn g).symm

theorem resolvent_rate_second_moment (B : H →L[ℂ] H) (hi : Function.Injective B)
    (hp : B.IsPositive) (hn : ‖B‖ ≤ 1) (g : H) :
    (∫ x : spectrum ℝ B, (spectralRate x.1)^2 ∂boundedVectorMeasure B hp.isSelfAdjoint (B g)) =
      ‖(1-B) g‖^2 := by
  rw [boundedVectorMeasure_resolvent_weight]
  unfold continuousWeightedMeasure
  change (∫ x : spectrum ℝ B, (spectralRate x.1)^2 ∂(boundedVectorMeasure B hp.isSelfAdjoint g).withDensity (fun x => ENNReal.ofReal (x.1^2))) = _
  rw [integral_withDensity_eq_integral_toReal_smul (measurable_subtype_coe.pow_const 2).ennreal_ofReal
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)),
    integral_congr_ae (rate_square_cancel B hi hp hn g)]
  have he := continuous_vector_norm_identity B hp.isSelfAdjoint g (1-spectrumCoordinate B)
  rw [map_sub, map_one, show (cfcHom hp.isSelfAdjoint) (spectrumCoordinate B) = B from cfcHom_id hp.isSelfAdjoint] at he
  exact he.symm

/-- A genuine L2 inverse representative from the integrable second moment. -/
theorem inverse_memLp_of_rate_square (B : H →L[ℂ] H) (hi : Function.Injective B)
    (hp : B.IsPositive) (hn : ‖B‖ ≤ 1) (f : H)
    (hr : Integrable (fun x : spectrum ℝ B => (spectralRate x.1)^2) (boundedVectorMeasure B hp.isSelfAdjoint f)) :
    MemLp (fun x : spectrum ℝ B => x.1⁻¹) 2 (boundedVectorMeasure B hp.isSelfAdjoint f) := by
  have hl : MemLp (fun x : spectrum ℝ B => spectralRate x.1) 2 (boundedVectorMeasure B hp.isSelfAdjoint f) :=
    (memLp_two_iff_integrable_sq (spectralRate_measurable.comp measurable_subtype_coe).aestronglyMeasurable).mpr hr
  apply (hl.add (memLp_const (1 : ℝ))).ae_eq
  filter_upwards [boundedVectorMeasure_ae_nonzero B hi hp hn f] with x hx
  change spectralRate x.1+1=x.1⁻¹
  simp only [spectralRate, if_neg hx, sub_add_cancel]

/-- The scalar inverse constructs an actual original resolvent preimage in H. -/
theorem resolvent_preimage_of_rate_square (B : H →L[ℂ] H) (hi : Function.Injective B)
    (hp : B.IsPositive) (hn : ‖B‖ ≤ 1) (f : H)
    (hr : Integrable (fun x : spectrum ℝ B => (spectralRate x.1)^2) (boundedVectorMeasure B hp.isSelfAdjoint f)) :
    ∃ g : H, B g = f := by
  let ha := inverse_memLp_of_rate_square B hi hp hn f hr
  have hprod : (fun x : spectrum ℝ B => (spectrumCoordinate B) x*x.1⁻¹)
      =ᵐ[boundedVectorMeasure B hp.isSelfAdjoint f] (fun _ => 1) := by
    filter_upwards [boundedVectorMeasure_ae_nonzero B hi hp hn f] with x hx
    exact mul_inv_cancel₀ hx
  have hpa : MemLp (fun x : spectrum ℝ B => (spectrumCoordinate B) x*x.1⁻¹) 2
      (boundedVectorMeasure B hp.isSelfAdjoint f) := (memLp_const (1 : ℝ)).ae_eq hprod.symm
  refine ⟨scalarVectorValue B hp.isSelfAdjoint f (fun x : spectrum ℝ B => x.1⁻¹) ha, ?_⟩
  have heq := scalarVectorValue_continuous_mul B hp.isSelfAdjoint f (spectrumCoordinate B) _ ha hpa
  rw [show (cfcHom hp.isSelfAdjoint) (spectrumCoordinate B) = B from cfcHom_id hp.isSelfAdjoint] at heq
  rw [heq, scalarVectorValue_congr B hp.isSelfAdjoint f _ (fun _ => 1) hpa (memLp_const (1 : ℝ)) hprod]
  have he := scalarVectorValue_continuous B hp.isSelfAdjoint f 1 (memLp_const (1 : ℝ))
  simpa only [map_one, ContinuousLinearMap.one_apply] using he

/-- Both original domain directions use integrability, not a totalized integral. -/
theorem original_domain_iff_second_moment (L : H →ₗ.[ℂ] H) (hL : IsSelfAdjoint L)
    (hp : Positive L) (f : H) :
    f ∈ L.domain ↔ Integrable (fun r : ℝ => r^2) (originalGeneratorMeasure L hL hp f) := by
  let B := resolvent L hL hp
  have hm : Integrable (fun r : ℝ => r^2) ((boundedVectorMeasure B (resolvent_selfAdjoint L hL hp) f).map (fun x => spectralRate x.1)) ↔ Integrable (fun x : spectrum ℝ B => (spectralRate x.1)^2) (boundedVectorMeasure B (resolvent_selfAdjoint L hL hp) f) :=
    integrable_map_measure (show AEStronglyMeasurable (fun r : ℝ => r^2) _ from (measurable_id.pow_const 2).aestronglyMeasurable)
      (spectralRate_measurable.comp measurable_subtype_coe).aemeasurable
  change f ∈ L.domain ↔ Integrable (fun r : ℝ => r^2) (generatorVectorMeasure B (resolvent_selfAdjoint L hL hp) f)
  unfold generatorVectorMeasure
  change f ∈ L.domain ↔ Integrable (fun r : ℝ => r^2) ((boundedVectorMeasure B (resolvent_selfAdjoint L hL hp) f).map (fun x => spectralRate x.1))
  rw [hm]
  constructor
  · intro hf
    obtain ⟨g,hg⟩ := (resolvent_range L hL hp).symm ▸ hf
    rw [← hg]
    exact resolvent_rate_square_integrable B (resolvent_injective L hL hp)
      (resolvent_positive L hL hp) (resolvent_contraction L hL hp) g
  · intro hr
    obtain ⟨g,hg⟩ := resolvent_preimage_of_rate_square B (resolvent_injective L hL hp)
      (resolvent_positive L hL hp) (resolvent_contraction L hL hp) f hr
    rw [← hg]
    exact resolvent_domain L hL hp g

theorem original_second_moment (L : H →ₗ.[ℂ] H) (hL : IsSelfAdjoint L)
    (hp : Positive L) (f : L.domain) :
    Integrable (fun r : ℝ => r^2) (originalGeneratorMeasure L hL hp (f : H)) ∧
      (∫ r, r^2 ∂originalGeneratorMeasure L hL hp (f : H)) = ‖L f‖^2 := by
  refine ⟨(original_domain_iff_second_moment L hL hp f).mp f.property, ?_⟩
  rw [originalGeneratorMeasure, generatorVectorMeasure, integral_map
    (spectralRate_measurable.comp measurable_subtype_coe).aemeasurable
    (show AEStronglyMeasurable (fun r : ℝ => r^2) _ from (measurable_id.pow_const 2).aestronglyMeasurable)]
  have hf := resolvent_shift L hL hp f
  have he := resolvent_rate_second_moment (resolvent L hL hp) (resolvent_injective L hL hp)
    (resolvent_positive L hL hp) (resolvent_contraction L hL hp) ((f : H)+L f)
  rw [hf] at he
  have hc : (1-resolvent L hL hp) ((f : H)+L f) = L f := by
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, hf]
    abel
  rw [hc] at he
  exact he

end QuantitativeClosures.Completion.Unbounded
