import QuantitativeClosures.Completion.Unbounded.ZeroAtom

noncomputable section
namespace QuantitativeClosures.Completion.Unbounded
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped NNReal
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Total measurable rate map. The assigned zero value is immaterial only
AFTER the zero-atom theorem. -/
def spectralRate (x : ℝ) : ℝ := if x = 0 then 0 else x⁻¹ - 1

theorem spectralRate_measurable : Measurable spectralRate :=
  Measurable.ite (measurableSet_singleton 0) measurable_const (measurable_id.inv.sub_const 1)

theorem spectralRate_nonneg {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ spectralRate x := by
  by_cases h0 : x = 0
  · simp [spectralRate, h0]
  · have hp : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm h0)
    simp only [spectralRate, if_neg h0]
    have hh : 1 ≤ x⁻¹ := by
      rw [← one_div]
      exact (le_div_iff₀ hp).mpr (by simpa using hx.2)
    linarith

/-- Pushforward of the constructed RMK measure, not a supplied profile. -/
def generatorVectorMeasure (B : H →L[ℂ] H) (hB : IsSelfAdjoint B) (f : H) : Measure ℝ :=
  Measure.map (spectralRate ∘ (Subtype.val : spectrum ℝ B → ℝ)) (boundedVectorMeasure B hB f)

instance generatorVectorMeasure_finite (B : H →L[ℂ] H) (hB : IsSelfAdjoint B) (f : H) :
    IsFiniteMeasure (generatorVectorMeasure B hB f) := by
  unfold generatorVectorMeasure
  infer_instance

theorem generatorVectorMeasure_mass (B : H →L[ℂ] H) (hB : IsSelfAdjoint B) (f : H) :
    (generatorVectorMeasure B hB f).real Set.univ = ‖f‖^2 := by
  rw [generatorVectorMeasure, map_measureReal_apply
    (spectralRate_measurable.comp measurable_subtype_coe) MeasurableSet.univ]
  exact boundedVectorMeasure_mass B hB f

theorem generatorVectorMeasure_nonnegative_support (B : H →L[ℂ] H)
    (hp : B.IsPositive) (hn : ‖B‖ ≤ 1) (f : H) :
    generatorVectorMeasure B hp.isSelfAdjoint f (Set.Iio 0) = 0 := by
  rw [generatorVectorMeasure, Measure.map_apply
    (spectralRate_measurable.comp measurable_subtype_coe) measurableSet_Iio]
  have he : (spectralRate ∘ (Subtype.val : spectrum ℝ B → ℝ)) ⁻¹' Set.Iio 0 = ∅ := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_empty_iff_false, iff_false, not_lt]
    exact spectralRate_nonneg (resolvent_spectrum_bounds B hp hn x.2)
  rw [he, measure_empty]

theorem boundedVectorMeasure_ae_nonzero (B : H →L[ℂ] H) (hi : Function.Injective B)
    (hp : B.IsPositive) (hn : ‖B‖ ≤ 1) (f : H) :
    ∀ᵐ x ∂boundedVectorMeasure B hp.isSelfAdjoint f, x.1 ≠ 0 := by
  rw [ae_iff]
  simpa only [not_not] using boundedVectorMeasure_zero_atom B hi hp hn f

def heatSpectrumMap (B : H →L[ℂ] H) (hp : B.IsPositive) (hn : ‖B‖ ≤ 1)
    (t : ℝ≥0) (ht : t ≠ 0) : ContinuousMap (spectrum ℝ B) ℝ :=
  ⟨fun x => heatProfile (t : ℝ) x.1, (heatOperator_continuous_profile B hp hn ht).restrict⟩

theorem generatorVectorMeasure_heat_integrable (B : H →L[ℂ] H) (hi : Function.Injective B)
    (hp : B.IsPositive) (hn : ‖B‖ ≤ 1) (f : H) (t : ℝ≥0) :
    Integrable (fun rate : ℝ => Real.exp (-(t : ℝ) * rate))
      (generatorVectorMeasure B hp.isSelfAdjoint f) := by
  have hm : Continuous (fun rate : ℝ => Real.exp (-(t : ℝ) * rate)) := by fun_prop
  apply (integrable_map_measure hm.aestronglyMeasurable
    (spectralRate_measurable.comp measurable_subtype_coe).aemeasurable).mpr
  by_cases ht : t = 0
  · simpa [ht, Function.comp_def] using (integrable_const (1 : ℝ) : Integrable (fun _ : spectrum ℝ B => (1 : ℝ)) (boundedVectorMeasure B hp.isSelfAdjoint f))
  · have hc : Integrable (heatSpectrumMap B hp hn t ht) (boundedVectorMeasure B hp.isSelfAdjoint f) :=
      (heatSpectrumMap B hp hn t ht).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
    apply hc.congr
    filter_upwards [boundedVectorMeasure_ae_nonzero B hi hp hn f] with x hx
    simp [heatSpectrumMap, heatProfile, spectralRate, hx]

/-- Actual Laplace representation for every time, including time zero. The
positive-time equality is a.e.; it does not identify the two values at zero. -/
theorem generatorVectorMeasure_correlation (B : H →L[ℂ] H) (hi : Function.Injective B)
    (hp : B.IsPositive) (hn : ‖B‖ ≤ 1) (f : H) (t : ℝ≥0) :
    (inner ℂ f (heatOperator B t f)).re =
      ∫ rate, Real.exp (-(t : ℝ) * rate) ∂generatorVectorMeasure B hp.isSelfAdjoint f := by
  by_cases ht : t = 0
  · simp only [ht, heatOperator_zero, ContinuousLinearMap.one_apply, NNReal.coe_zero,
      neg_zero, zero_mul, Real.exp_zero, integral_const, smul_eq_mul, mul_one]
    rw [generatorVectorMeasure_mass]
    exact (norm_sq_eq_re_inner (𝕜 := ℂ) f).symm
  · rw [generatorVectorMeasure, integral_map
      (spectralRate_measurable.comp measurable_subtype_coe).aemeasurable
      (by exact (show Continuous (fun rate : ℝ => Real.exp (-(t : ℝ) * rate)) from by fun_prop).aestronglyMeasurable)]
    have he : (fun x : spectrum ℝ B => Real.exp (-(t : ℝ) * spectralRate x.1)) =ᵐ[boundedVectorMeasure B hp.isSelfAdjoint f]
        (fun x => (heatSpectrumMap B hp hn t ht) x) := by
      filter_upwards [boundedVectorMeasure_ae_nonzero B hi hp hn f] with x hx
      simp [spectralRate, heatSpectrumMap, heatProfile, hx]
    change (inner ℂ f (heatOperator B t f)).re = ∫ x, Real.exp (-(t : ℝ) * spectralRate x.1) ∂boundedVectorMeasure B hp.isSelfAdjoint f
    rw [integral_congr_ae he]
    change (inner ℂ f (heatOperator B t f)).re = ∫ x, (heatSpectrumMap B hp hn t ht) x ∂boundedVectorMeasure B hp.isSelfAdjoint f
    rw [boundedVectorMeasure_integral]
    have hc := cfc_apply (heatProfile (t : ℝ)) B hp.isSelfAdjoint
      (heatOperator_continuous_profile B hp hn ht)
    simp only [heatOperator, if_neg ht]
    rw [hc]
    rfl

/-- Original generator return uses its constructed inverse and actual graph. -/
def originalGeneratorMeasure (L : H →ₗ.[ℂ] H) (hL : IsSelfAdjoint L) (hp : Positive L)
    (f : H) : Measure ℝ :=
  generatorVectorMeasure (resolvent L hL hp) (resolvent_selfAdjoint L hL hp) f

/-- Mass return on the original possibly unbounded generator graph. -/
theorem originalGeneratorMeasure_mass (L : H →ₗ.[ℂ] H) (hL : IsSelfAdjoint L)
    (hp : Positive L) (f : H) : (originalGeneratorMeasure L hL hp f).real Set.univ = ‖f‖^2 :=
  generatorVectorMeasure_mass (resolvent L hL hp) (resolvent_selfAdjoint L hL hp) f

/-- Nonnegative-rate support is earned for the original graph, not supplied. -/
theorem originalGeneratorMeasure_nonnegative_support (L : H →ₗ.[ℂ] H)
    (hL : IsSelfAdjoint L) (hp : Positive L) (f : H) :
    originalGeneratorMeasure L hL hp f (Set.Iio 0) = 0 :=
  generatorVectorMeasure_nonnegative_support (resolvent L hL hp)
    (resolvent_positive L hL hp) (resolvent_contraction L hL hp) f

/-- Laplace return for heat constructed from the actual original resolvent.
Identification with an independently supplied same-generator semigroup is a
separate domain-and-uniqueness obligation. -/
theorem originalGeneratorMeasure_correlation (L : H →ₗ.[ℂ] H)
    (hL : IsSelfAdjoint L) (hp : Positive L) (f : H) (t : ℝ≥0) :
    (inner ℂ f (heatOperator (resolvent L hL hp) t f)).re =
      ∫ rate, Real.exp (-(t : ℝ) * rate) ∂originalGeneratorMeasure L hL hp f :=
  generatorVectorMeasure_correlation (resolvent L hL hp) (resolvent_injective L hL hp)
    (resolvent_positive L hL hp) (resolvent_contraction L hL hp) f t

theorem originalGeneratorMeasure_heat_integrable (L : H →ₗ.[ℂ] H)
    (hL : IsSelfAdjoint L) (hp : Positive L) (f : H) (t : ℝ≥0) :
    Integrable (fun rate : ℝ => Real.exp (-(t : ℝ) * rate)) (originalGeneratorMeasure L hL hp f) :=
  generatorVectorMeasure_heat_integrable (resolvent L hL hp) (resolvent_injective L hL hp)
    (resolvent_positive L hL hp) (resolvent_contraction L hL hp) f t

end QuantitativeClosures.Completion.Unbounded
