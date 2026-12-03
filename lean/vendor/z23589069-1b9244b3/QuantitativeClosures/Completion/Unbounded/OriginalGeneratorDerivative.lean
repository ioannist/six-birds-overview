import QuantitativeClosures.Completion.Unbounded.GeneratorFilterLimit

noncomputable section
namespace QuantitativeClosures.Completion.Unbounded
set_option autoImplicit false
set_option maxHeartbeats 1000000
open MeasureTheory Filter Topology
open scoped NNReal
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Real-time parameterization; all derivative limits below use strictly positive time. -/
def heatReal (B : H →L[ℂ] H) (t : ℝ) : H →L[ℂ] H := heatOperator B (Real.toNNReal t)

def heatQuotientMap (B : H →L[ℂ] H) (hp : B.IsPositive) (hn : ‖B‖ ≤ 1)
    (t : ℝ) (ht : 0<t) : C(spectrum ℝ B, ℝ) :=
  t⁻¹ • (heatSpectrumMap B hp hn (Real.toNNReal t)
    (ne_of_gt (Real.toNNReal_pos.mpr ht))-1)

theorem heatQuotientMap_apply (B : H →L[ℂ] H) (hp : B.IsPositive) (hn : ‖B‖ ≤ 1)
    (t : ℝ) (ht : 0<t) (x : spectrum ℝ B) :
    heatQuotientMap B hp hn t ht x = heatQuotient t x.1 := by
  change t⁻¹ * (heatProfile (Real.toNNReal t : ℝ) x.1-1) = (heatProfile t x.1-1)/t
  rw [Real.coe_toNNReal t ht.le]
  ring

theorem heatQuotient_memLp (B : H →L[ℂ] H) (hp : B.IsPositive) (hn : ‖B‖ ≤ 1)
    (f : H) (t : ℝ) (ht : 0<t) :
    MemLp (fun x : spectrum ℝ B => heatQuotient t x.1) 2 (boundedVectorMeasure B hp.isSelfAdjoint f) := by
  have hu := boundedBorel_memLp B hp.isSelfAdjoint f (heatQuotientMap B hp hn t ht)
    (heatQuotientMap B hp hn t ht).continuous.measurable ‖heatQuotientMap B hp hn t ht‖
    (fun x => (heatQuotientMap B hp hn t ht).norm_coe_le_norm x)
  exact hu.ae_eq (Eventually.of_forall (heatQuotientMap_apply B hp hn t ht))

theorem heatQuotient_scalarValue (B : H →L[ℂ] H) (hp : B.IsPositive) (hn : ‖B‖ ≤ 1)
    (f : H) (t : ℝ) (ht : 0<t) :
    scalarVectorValue B hp.isSelfAdjoint f (fun x : spectrum ℝ B => heatQuotient t x.1)
      (heatQuotient_memLp B hp hn f t ht) = t⁻¹ • (heatReal B t f-f) := by
  have hu := boundedBorel_memLp B hp.isSelfAdjoint f (heatQuotientMap B hp hn t ht)
    (heatQuotientMap B hp hn t ht).continuous.measurable ‖heatQuotientMap B hp hn t ht‖
    (fun x => (heatQuotientMap B hp hn t ht).norm_coe_le_norm x)
  have he := scalarVectorValue_continuous B hp.isSelfAdjoint f (heatQuotientMap B hp hn t ht) hu
  have hh : (cfcHom hp.isSelfAdjoint) (heatSpectrumMap B hp hn (Real.toNNReal t)
      (ne_of_gt (Real.toNNReal_pos.mpr ht))) = heatReal B t := by
    simp only [heatReal, heatOperator, if_neg (ne_of_gt (Real.toNNReal_pos.mpr ht))]
    exact (cfc_apply (heatProfile (Real.toNNReal t : ℝ)) B hp.isSelfAdjoint
      (heatOperator_continuous_profile B hp hn (ne_of_gt (Real.toNNReal_pos.mpr ht)))).symm
  have hcongr := scalarVectorValue_congr B hp.isSelfAdjoint f
    (heatQuotientMap B hp hn t ht) (fun x : spectrum ℝ B => heatQuotient t x.1)
    hu (heatQuotient_memLp B hp hn f t ht)
    (Eventually.of_forall (heatQuotientMap_apply B hp hn t ht))
  rw [← hcongr, he]
  simp only [heatQuotientMap, map_smul, map_sub, map_one, hh,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply]

/-- The actual original generator is the full positive-time strong derivative. -/
theorem original_generator_right_derivative (L : H →ₗ.[ℂ] H) (hL : IsSelfAdjoint L)
    (hp : Positive L) (f : L.domain) :
    Tendsto (fun t : ℝ => t⁻¹ • (heatReal (resolvent L hL hp) t f-(f : H)))
      (𝓝[>] 0) (𝓝 (-L f)) := by
  let B := resolvent L hL hp
  let hl := original_rate_memLp L hL hp f
  have hnval : scalarVectorValue B (resolvent_selfAdjoint L hL hp) f
      (fun x : spectrum ℝ B => -spectralRate x.1) hl.neg = -L f := by
    unfold scalarVectorValue
    change (scalarVectorExtension B (resolvent_selfAdjoint L hL hp) f) (hl.neg.toLp (-(fun x : spectrum ℝ B => spectralRate x.1))) = _
    rw [MemLp.toLp_neg hl, map_neg]
    exact congrArg Neg.neg (original_generator_scalarValue L hL hp f)
  have hi := heatQuotient_integral_error_tendsto B (resolvent_injective L hL hp)
    (resolvent_positive L hL hp) (resolvent_contraction L hL hp) f
    ((memLp_two_iff_integrable_sq (spectralRate_measurable.comp measurable_subtype_coe).aestronglyMeasurable).mp hl)
  have hs : Tendsto (fun t : ℝ => ‖t⁻¹ • (heatReal B t f-(f : H)) - (-L f)‖^2)
      (𝓝[>] 0) (𝓝 0) := by
    apply hi.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have he := scalarVectorValue_difference_norm B (resolvent_selfAdjoint L hL hp) f
      (fun x : spectrum ℝ B => heatQuotient t x.1) (fun x : spectrum ℝ B => -spectralRate x.1)
      (heatQuotient_memLp B (resolvent_positive L hL hp) (resolvent_contraction L hL hp) f t ht) hl.neg
    rw [heatQuotient_scalarValue B (resolvent_positive L hL hp) (resolvent_contraction L hL hp) f t ht, hnval] at he
    simpa only [sub_neg_eq_add] using he.symm
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hs
  simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _), Real.sqrt_zero] using hsqrt

end QuantitativeClosures.Completion.Unbounded
