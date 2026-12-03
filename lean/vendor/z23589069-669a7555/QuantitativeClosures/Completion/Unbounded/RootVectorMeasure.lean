import QuantitativeClosures.Completion.Unbounded.GeneratorMeasure
noncomputable section
namespace QuantitativeClosures.Completion.Unbounded
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
/-- Actual coordinate function on the compact bounded spectrum. -/
def spectrumCoordinate (B : H →L[ℂ] H) : ContinuousMap (spectrum ℝ B) ℝ :=
  ⟨Subtype.val, continuous_subtype_val⟩
theorem root_vector_continuous_weight (B : H →L[ℂ] H) (hp : B.IsPositive)
    (g : H) (h : ContinuousMap (spectrum ℝ B) ℝ) :
    ∫ x, h x ∂boundedVectorMeasure B hp.isSelfAdjoint (boundedRoot B g) =
      ∫ x, h x * x.1 ∂boundedVectorMeasure B hp.isSelfAdjoint g := by
  have hK : (boundedRoot B).IsPositive :=
    (ContinuousLinearMap.nonneg_iff_isPositive _).mp (CFC.sqrt_nonneg B)
  have hKB : Commute (boundedRoot B) B := by
    simpa only [boundedRoot_square B hp] using
      (Commute.refl (boundedRoot B)).mul_right (Commute.refl (boundedRoot B))
  have hBK := hKB.symm
  have hs : Commute (star B) (boundedRoot B) := by simpa only [hp.isSelfAdjoint.star_eq] using hBK
  have hc := Commute.cfcHom hp.isSelfAdjoint hBK hs h
  have he : boundedRoot B * (cfcHom hp.isSelfAdjoint) h * boundedRoot B = (cfcHom hp.isSelfAdjoint) h * B := by
    rw [← hc.eq, mul_assoc, boundedRoot_square B hp]
  have hr := boundedVectorMeasure_integral B hp.isSelfAdjoint g (h*spectrumCoordinate B)
  rw [map_mul] at hr
  have hid : (cfcHom hp.isSelfAdjoint) (spectrumCoordinate B) = B := cfcHom_id hp.isSelfAdjoint
  rw [hid] at hr
  change (∫ x, h x*x.1 ∂boundedVectorMeasure B hp.isSelfAdjoint g) =
    (inner ℂ g (((cfcHom hp.isSelfAdjoint) h * B) g)).re at hr
  rw [boundedVectorMeasure_integral, hr, hK.inner_left_eq_inner_right]
  change (inner ℂ g ((boundedRoot B * (cfcHom hp.isSelfAdjoint) h * boundedRoot B) g)).re = _
  rw [he]
def coordinateWeightedMeasure (B : H →L[ℂ] H) (hB : IsSelfAdjoint B) (g : H) : Measure (spectrum ℝ B) :=
  (boundedVectorMeasure B hB g).withDensity (fun x => ENNReal.ofReal x.1)
theorem coordinateWeightedMeasure_finite (B : H →L[ℂ] H) (hp : B.IsPositive) (hn : ‖B‖ ≤ 1) (g : H) :
    IsFiniteMeasure (coordinateWeightedMeasure B hp.isSelfAdjoint g) := by
  apply isFiniteMeasure_withDensity
  apply ne_of_lt
  calc
    (∫⁻ (x : spectrum ℝ B), ENNReal.ofReal x.1 ∂boundedVectorMeasure B hp.isSelfAdjoint g) ≤
      (∫⁻ (x : spectrum ℝ B), (1 : ℝ≥0∞) ∂boundedVectorMeasure B hp.isSelfAdjoint g) := by
      apply lintegral_mono
      intro x
      simpa using ENNReal.ofReal_le_ofReal (resolvent_spectrum_bounds B hp hn x.2).2
    _ < ∞ := by simp

/-- RMK uniqueness earns the measure weighting identity. Regularity of the
weighted measure follows from proved finiteness on the compact scalar spectrum;
no separability of the Hilbert carrier is assumed. -/
theorem boundedVectorMeasure_root_weight (B : H →L[ℂ] H) (hp : B.IsPositive) (hn : ‖B‖ ≤ 1) (g : H) :
    boundedVectorMeasure B hp.isSelfAdjoint (boundedRoot B g) = coordinateWeightedMeasure B hp.isSelfAdjoint g := by
  letI := coordinateWeightedMeasure_finite B hp hn g
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro h
  change (∫ x, h.toContinuousMap x ∂boundedVectorMeasure B hp.isSelfAdjoint (boundedRoot B g)) = _
  rw [root_vector_continuous_weight B hp]
  unfold coordinateWeightedMeasure
  rw [integral_withDensity_eq_integral_toReal_smul measurable_subtype_coe.ennreal_ofReal
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x => by
    change h x * x.1 = (ENNReal.ofReal x.1).toReal • h x
    rw [ENNReal.toReal_ofReal (resolvent_spectrum_bounds B hp hn x.2).1, smul_eq_mul, mul_comm])

/-- Integrability is earned before any totalized Bochner moment is used. -/
theorem root_generator_rate_integrable (B : H →L[ℂ] H) (hi : Function.Injective B)
    (hp : B.IsPositive) (hn : ‖B‖ ≤ 1) (g : H) :
    Integrable (fun rate : ℝ => rate) (generatorVectorMeasure B hp.isSelfAdjoint (boundedRoot B g)) := by
  apply (integrable_map_measure measurable_id.aestronglyMeasurable
    (spectralRate_measurable.comp measurable_subtype_coe).aemeasurable).mpr
  change Integrable (fun x : spectrum ℝ B => spectralRate x.1)
    (boundedVectorMeasure B hp.isSelfAdjoint (boundedRoot B g))
  rw [boundedVectorMeasure_root_weight B hp hn]
  unfold coordinateWeightedMeasure
  apply (integrable_withDensity_iff measurable_subtype_coe.ennreal_ofReal
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))).mpr
  have hc : Integrable (fun x : spectrum ℝ B => 1-x.1) (boundedVectorMeasure B hp.isSelfAdjoint g) :=
    (continuous_const.sub continuous_subtype_val).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  apply hc.congr
  filter_upwards [boundedVectorMeasure_ae_nonzero B hi hp hn g] with x hx
  rw [ENNReal.toReal_ofReal (resolvent_spectrum_bounds B hp hn x.2).1]
  simp only [spectralRate, if_neg hx, sub_mul, inv_mul_cancel₀ hx, one_mul]

theorem root_generator_first_moment (B : H →L[ℂ] H) (hi : Function.Injective B)
    (hp : B.IsPositive) (hn : ‖B‖ ≤ 1) (g : H) :
    (∫ rate, rate ∂generatorVectorMeasure B hp.isSelfAdjoint (boundedRoot B g)) =
      ‖boundedComplementRoot B g‖^2 := by
  rw [generatorVectorMeasure]
  change (∫ rate : ℝ, id rate ∂Measure.map (spectralRate ∘ (Subtype.val : spectrum ℝ B → ℝ)) (boundedVectorMeasure B hp.isSelfAdjoint (boundedRoot B g))) = _
  rw [integral_map
    (spectralRate_measurable.comp measurable_subtype_coe).aemeasurable measurable_id.aestronglyMeasurable]
  change (∫ x : spectrum ℝ B, spectralRate x.1 ∂boundedVectorMeasure B hp.isSelfAdjoint (boundedRoot B g)) = _
  rw [boundedVectorMeasure_root_weight B hp hn]
  unfold coordinateWeightedMeasure
  rw [integral_withDensity_eq_integral_toReal_smul measurable_subtype_coe.ennreal_ofReal
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  have he : (fun x : spectrum ℝ B => (ENNReal.ofReal x.1).toReal • spectralRate x.1) =ᵐ[boundedVectorMeasure B hp.isSelfAdjoint g]
      (fun x => (1-spectrumCoordinate B) x) := by
    filter_upwards [boundedVectorMeasure_ae_nonzero B hi hp hn g] with x hx
    change (ENNReal.ofReal x.1).toReal • spectralRate x.1 = 1-x.1
    rw [ENNReal.toReal_ofReal (resolvent_spectrum_bounds B hp hn x.2).1, smul_eq_mul]
    simp only [spectralRate, if_neg hx, mul_sub, mul_inv_cancel₀ hx, mul_one]
  rw [integral_congr_ae he]
  change (∫ x, (1-spectrumCoordinate B) x ∂boundedVectorMeasure B hp.isSelfAdjoint g) = _
  rw [boundedVectorMeasure_integral, map_sub, map_one]
  have hid : (cfcHom hp.isSelfAdjoint) (spectrumCoordinate B) = B := cfcHom_id hp.isSelfAdjoint
  rw [hid]
  have hC : IsSelfAdjoint (boundedComplementRoot B) := .of_nonneg (CFC.sqrt_nonneg (1-B))
  have hadj : (boundedComplementRoot B).adjoint = boundedComplementRoot B := hC.star_eq
  have hnC := (boundedComplementRoot B).apply_norm_sq_eq_inner_adjoint_right g
  rw [hadj] at hnC
  have hs := congrArg (fun T : H →L[ℂ] H => T g) (boundedComplementRoot_square B hp hn)
  change boundedComplementRoot B (boundedComplementRoot B g) = (1-B) g at hs
  change ‖boundedComplementRoot B g‖^2 = (inner ℂ g (boundedComplementRoot B (boundedComplementRoot B g))).re at hnC
  rw [hs] at hnC
  exact hnC.symm
/-- Forward moment return on the ACTUAL unbounded root graph domain. -/
theorem canonicalRoot_moment (B : H →L[ℂ] H) (hi : Function.Injective B)
    (hp : B.IsPositive) (hn : ‖B‖ ≤ 1) (f : (canonicalRoot B hi hp).domain) :
    Integrable (fun rate : ℝ => rate) (generatorVectorMeasure B hp.isSelfAdjoint (f : H)) ∧
    (∫ rate, rate ∂generatorVectorMeasure B hp.isSelfAdjoint (f : H)) = ‖canonicalRoot B hi hp f‖^2 := by
  rcases f with ⟨f, hf⟩
  change f ∈ (boundedRoot B).range at hf
  rcases hf with ⟨g, rfl⟩
  refine ⟨root_generator_rate_integrable B hi hp hn g, ?_⟩
  change (∫ rate, rate ∂generatorVectorMeasure B hp.isSelfAdjoint (boundedRoot B g)) = _
  rw [root_generator_first_moment B hi hp hn]
  have he := rootGraph_apply (boundedRoot B) (boundedComplementRoot B)
    (boundedRoot_injective B hi hp) g
  change ‖boundedComplementRoot B g‖^2 = ‖rootGraph (boundedRoot B) (boundedComplementRoot B)
    (boundedRoot_injective B hi hp) ⟨boundedRoot B g, _⟩‖^2
  rw [he]

/-- Forward integrability and moment equality for the actual root-domain
candidate of the original possibly unbounded graph. -/
theorem positiveSquareRoot_moment (L : H →ₗ.[ℂ] H) (hL : IsSelfAdjoint L)
    (hp : Positive L) (f : (positiveSquareRoot L hL hp).domain) :
    Integrable (fun rate : ℝ => rate) (originalGeneratorMeasure L hL hp (f : H)) ∧
    (∫ rate, rate ∂originalGeneratorMeasure L hL hp (f : H)) = ‖positiveSquareRoot L hL hp f‖^2 :=
  canonicalRoot_moment (resolvent L hL hp) (resolvent_injective L hL hp)
    (resolvent_positive L hL hp) (resolvent_contraction L hL hp) f
end QuantitativeClosures.Completion.Unbounded
