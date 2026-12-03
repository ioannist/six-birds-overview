import QuantitativeClosures.Completion.Unbounded.VectorMeasure
import QuantitativeClosures.Completion.Unbounded.SemigroupCalculus

noncomputable section
namespace QuantitativeClosures.Completion.Unbounded
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped NNReal
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Continuous taper, indexed without division by zero. -/
def zeroTaper (n : ℕ) (x : ℝ) : ℝ := max 0 (1 - (n + 1 : ℝ) * x)

theorem zeroTaper_continuous (n : ℕ) : Continuous (zeroTaper n) :=
  continuous_const.max (continuous_const.sub (continuous_const.mul continuous_id))

theorem zeroTaper_bounds (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ zeroTaper n x ∧ zeroTaper n x ≤ 1 := by
  have hn : 0 ≤ (n + 1 : ℝ) := by positivity
  exact ⟨le_max_left _ _, max_le zero_le_one (by nlinarith)⟩

theorem zeroTaper_weighted_bound (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ zeroTaper n x * x ∧ zeroTaper n x * x ≤ (n + 1 : ℝ)⁻¹ := by
  have hn : 0 < (n + 1 : ℝ) := by positivity
  have hb := zeroTaper_bounds n hx
  refine ⟨mul_nonneg hb.1 hx, ?_⟩
  by_cases ht : 1 - (n + 1 : ℝ) * x ≤ 0
  · simp [zeroTaper, max_eq_left ht, le_of_lt (inv_pos.mpr hn)]
  · have ht' : (n + 1 : ℝ) * x ≤ 1 := by linarith
    have hxi : x ≤ (n + 1 : ℝ)⁻¹ := by
      rw [← one_div]
      exact (le_div_iff₀ hn).mpr (by nlinarith)
    exact (mul_le_of_le_one_left hx hb.2).trans hxi

theorem zeroTaper_tendsto {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun n => zeroTaper n x) atTop (𝓝 (if x = 0 then 1 else 0)) := by
  by_cases h0 : x = 0
  · simp [h0, zeroTaper]
  · have hp : 0 < x := lt_of_le_of_ne hx (Ne.symm h0)
    have ht : Tendsto (fun n : ℕ => (n + 1 : ℝ) * x) atTop atTop :=
      (tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)).atTop_mul_const hp
    have he : ∀ᶠ n : ℕ in atTop, 1 ≤ (n + 1 : ℝ) * x := ht.eventually_ge_atTop 1
    apply tendsto_const_nhds.congr'
    filter_upwards [he] with n hn
    simp [zeroTaper, max_eq_left (sub_nonpos.mpr hn), h0]

def zeroTaperOperator (B : H →L[ℂ] H) (n : ℕ) : H →L[ℂ] H := cfc (zeroTaper n) B

theorem zeroTaperOperator_contraction (B : H →L[ℂ] H) (hp : B.IsPositive)
    (hn : ‖B‖ ≤ 1) (n : ℕ) : ‖zeroTaperOperator B n‖ ≤ 1 := by
  apply norm_cfc_le zero_le_one
  intro x hx
  have hb := zeroTaper_bounds n (resolvent_spectrum_bounds B hp hn hx).1
  simpa only [Real.norm_eq_abs, abs_of_nonneg hb.1] using hb.2

theorem zeroTaperOperator_weighted_bound (B : H →L[ℂ] H) (hp : B.IsPositive)
    (hn : ‖B‖ ≤ 1) (n : ℕ) : ‖zeroTaperOperator B n * B‖ ≤ (n + 1 : ℝ)⁻¹ := by
  have he : zeroTaperOperator B n * B = cfc (fun x => zeroTaper n x * x) B := by
    change cfc (zeroTaper n) B * B = cfc (fun x => zeroTaper n x * id x) B
    rw [cfc_mul _ _ B (zeroTaper_continuous n).continuousOn continuousOn_id]
    change cfc (zeroTaper n) B * B = cfc (zeroTaper n) B * cfc (fun x : ℝ => x) B
    rw [cfc_id' ℝ B hp.isSelfAdjoint]
  rw [he]
  apply norm_cfc_le (by positivity)
  intro x hx
  have hb := zeroTaper_weighted_bound n (resolvent_spectrum_bounds B hp hn hx).1
  simpa only [Real.norm_eq_abs, abs_of_nonneg hb.1] using hb.2

/-- Dense range upgrades the weighted norm estimate to strong convergence on
all vectors of an arbitrary Hilbert space. -/
theorem zeroTaperOperator_strong_zero (B : H →L[ℂ] H) (hi : Function.Injective B)
    (hp : B.IsPositive) (hn : ‖B‖ ≤ 1) (f : H) :
    Tendsto (fun n => zeroTaperOperator B n f) atTop (𝓝 0) := by
  apply strong_limit_of_dense_range (fun n => zeroTaperOperator B n) 1
    (zeroTaperOperator_contraction B hp hn) B (selfAdjoint_dense_range B hi hp.isSelfAdjoint)
  intro g
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have ht : Tendsto (fun n : ℕ => (n + 1 : ℝ)⁻¹ * ‖g‖) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop))).mul_const ‖g‖
  apply squeeze_zero (fun _ => norm_nonneg _) ?_ ht
  intro n
  exact ((zeroTaperOperator B n * B).le_opNorm g).trans
    (mul_le_mul_of_nonneg_right (zeroTaperOperator_weighted_bound B hp hn n) (norm_nonneg g))

def zeroTaperMap (B : H →L[ℂ] H) (n : ℕ) : ContinuousMap (spectrum ℝ B) ℝ :=
  ⟨fun x => zeroTaper n x, (zeroTaper_continuous n).comp continuous_subtype_val⟩

theorem zeroTaperMap_integrable (B : H →L[ℂ] H) (hB : IsSelfAdjoint B)
    (f : H) (n : ℕ) : Integrable (zeroTaperMap B n) (boundedVectorMeasure B hB f) :=
  (zeroTaperMap B n).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The actual represented integrals converge to zero, without a supplied
spectral-measure identity. -/
theorem zeroTaper_integral_zero (B : H →L[ℂ] H) (hi : Function.Injective B)
    (hp : B.IsPositive) (hn : ‖B‖ ≤ 1) (f : H) :
    Tendsto (fun n => ∫ x, zeroTaper n x.1 ∂boundedVectorMeasure B hp.isSelfAdjoint f)
      atTop (𝓝 0) := by
  have ht := (Continuous.inner (𝕜 := ℂ) (continuous_const : Continuous (fun _ : H => f)) (continuous_id : Continuous (fun x : H => x))).continuousAt.tendsto.comp
    (zeroTaperOperator_strong_zero B hi hp hn f)
  have hr := Complex.continuous_re.continuousAt.tendsto.comp ht
  convert hr using 1
  · ext n
    change (∫ x, (zeroTaperMap B n) x ∂boundedVectorMeasure B hp.isSelfAdjoint f) = (inner ℂ f (zeroTaperOperator B n f)).re
    rw [boundedVectorMeasure_integral B hp.isSelfAdjoint f (zeroTaperMap B n)]
    congr 2
    exact congrArg (fun T : H →L[ℂ] H => T f)
      (cfc_apply (zeroTaper n) B hp.isSelfAdjoint (zeroTaper_continuous n).continuousOn).symm
  · simp

/-- The zero-point inverse image is Borel even when zero is absent from the
actual spectrum (in particular on the zero Hilbert space). -/
theorem spectrum_zero_measurable (B : H →L[ℂ] H) :
    MeasurableSet {x : spectrum ℝ B | x.1 = 0} :=
  isClosed_eq continuous_subtype_val continuous_const |>.measurableSet

/-- Dominated convergence identifies the taper integral limit with the atom. -/
theorem zeroTaper_integral_atom (B : H →L[ℂ] H) (hp : B.IsPositive)
    (hn : ‖B‖ ≤ 1) (f : H) :
    Tendsto (fun n => ∫ x, zeroTaper n x.1 ∂boundedVectorMeasure B hp.isSelfAdjoint f)
      atTop (𝓝 ((boundedVectorMeasure B hp.isSelfAdjoint f).real {x | x.1 = 0})) := by
  have ht := tendsto_integral_of_dominated_convergence
    (μ := boundedVectorMeasure B hp.isSelfAdjoint f)
    (F := fun n (x : spectrum ℝ B) => zeroTaper n x.1)
    (f := ({x : spectrum ℝ B | x.1 = 0} : Set (spectrum ℝ B)).indicator (fun _ => (1 : ℝ)))
    (fun _ => (1 : ℝ))
    (fun n => (zeroTaperMap B n).continuous.aestronglyMeasurable)
    (integrable_const 1) ?_ ?_
  · change Tendsto _ atTop (𝓝 (∫ x, ({x : spectrum ℝ B | x.1 = 0} : Set (spectrum ℝ B)).indicator 1 x ∂boundedVectorMeasure B hp.isSelfAdjoint f)) at ht
    rwa [integral_indicator_one (spectrum_zero_measurable B)] at ht
  · intro n
    exact Filter.Eventually.of_forall (fun x => by
      have hb := zeroTaper_bounds n (resolvent_spectrum_bounds B hp hn x.2).1
      simpa only [Real.norm_eq_abs, abs_of_nonneg hb.1] using hb.2)
  · exact Filter.Eventually.of_forall (fun x => by
      simpa only [Set.indicator_apply, Set.mem_setOf_eq] using
        zeroTaper_tendsto (resolvent_spectrum_bounds B hp hn x.2).1)

/-- Injectivity of the actual resolvent eliminates the zero atom of its
constructed RMK measure. No spectral-profile premise is supplied. -/
theorem boundedVectorMeasure_zero_atom (B : H →L[ℂ] H) (hi : Function.Injective B)
    (hp : B.IsPositive) (hn : ‖B‖ ≤ 1) (f : H) :
    boundedVectorMeasure B hp.isSelfAdjoint f {x | x.1 = 0} = 0 := by
  have he : (boundedVectorMeasure B hp.isSelfAdjoint f).real {x | x.1 = 0} = 0 :=
    tendsto_nhds_unique (zeroTaper_integral_atom B hp hn f)
      (zeroTaper_integral_zero B hi hp hn f)
  exact (ENNReal.toReal_eq_zero_iff _).mp he |>.resolve_right (measure_ne_top _ _)

end QuantitativeClosures.Completion.Unbounded
