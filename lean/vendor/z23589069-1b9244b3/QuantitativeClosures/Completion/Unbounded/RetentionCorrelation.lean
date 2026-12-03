import QuantitativeClosures.Completion.Unbounded.SuppliedDynamicsReturns
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
noncomputable section
namespace QuantitativeClosures.Completion.Unbounded
set_option autoImplicit false
set_option maxHeartbeats 1000000
open MeasureTheory
open scoped NNReal
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Bounded Laplace Jensen for arbitrary unit vectors; no form-domain premise. -/
theorem supplied_correlation_power (U : StrongSemigroup H) (L : H →ₗ.[ℂ] H)
    (hL : IsSelfAdjoint L) (hp : Positive L) (hg : U.generatorGraph=negativeGeneratorGraph L)
    (f : H) (hf : ‖f‖=1) (t0 t : ℝ≥0) (h0 : 0<(t0:ℝ)) (ht : t0≤t) :
    ((inner ℂ f (U.operators t0 f)).re)^((t:ℝ)/(t0:ℝ)) ≤
      (inner ℂ f (U.operators t f)).re := by
  let mu := originalGeneratorMeasure L hL hp f
  have hm : mu.real Set.univ=1 := by rw [originalGeneratorMeasure_mass,hf]; norm_num
  letI : IsProbabilityMeasure mu := isProbabilityMeasure_iff_real.mpr hm
  let p := (t:ℝ)/(t0:ℝ)
  have hp1 : 1≤p := (le_div_iff₀ h0).mpr (by simpa only [one_mul] using (show (t0:ℝ)≤(t:ℝ) from ht))
  have hp0 : 0≤p := le_trans zero_le_one hp1
  have hi := originalGeneratorMeasure_heat_integrable L hL hp f t0
  have hj := originalGeneratorMeasure_heat_integrable L hL hp f t
  have he : ∀ r : ℝ, (Real.exp (-(t0:ℝ)*r))^p=Real.exp (-(t:ℝ)*r) := by
    intro r
    rw [← Real.exp_mul]
    congr 1
    dsimp [p]
    field_simp
  have hir : Integrable ((fun x : ℝ => x^p) ∘ (fun r : ℝ => Real.exp (-(t0:ℝ)*r))) mu := by
    simpa only [Function.comp_def,he] using hj
  have hJ := (convexOn_rpow hp1).map_integral_le
    (Real.continuous_rpow_const hp0).continuousOn isClosed_Ici
    (Filter.Eventually.of_forall (fun r => (Real.exp_pos _).le)) hi hir
  rw [supplied_rate_correlation U L hL hp hg f t0,supplied_rate_correlation U L hL hp hg f t]
  simpa only [Function.comp_def,he] using hJ

/-- Original all-time correlation is antitone, including t=0. -/
theorem supplied_correlation_antitone (U : StrongSemigroup H) (L : H →ₗ.[ℂ] H)
    (hL : IsSelfAdjoint L) (hp : Positive L) (hg : U.generatorGraph=negativeGeneratorGraph L)
    (f : H) (s t : ℝ≥0) (hst : s≤t) :
    (inner ℂ f (U.operators t f)).re≤(inner ℂ f (U.operators s f)).re := by
  rw [supplied_rate_correlation U L hL hp hg f t,supplied_rate_correlation U L hL hp hg f s]
  apply integral_mono_ae (originalGeneratorMeasure_heat_integrable L hL hp f t)
    (originalGeneratorMeasure_heat_integrable L hL hp f s)
  have ha : ∀ᵐ r ∂originalGeneratorMeasure L hL hp f, 0≤r := by
    rw [ae_iff]
    simpa only [not_le,Set.Iio] using originalGeneratorMeasure_nonnegative_support L hL hp f
  filter_upwards [ha] with r hr
  apply Real.exp_le_exp.mpr
  have hstR : (s:ℝ)≤(t:ℝ) := by exact_mod_cast hst
  nlinarith

/-- Closure at t0 supplies retained correlation without commuting P and U. -/
theorem closure_retained_correlation (U : StrongSemigroup H) (L : H →ₗ.[ℂ] H)
    (hL : IsSelfAdjoint L) (hp : Positive L) (hg : U.generatorGraph=negativeGeneratorGraph L)
    (P : H →L[ℂ] H) (t0 : ℝ≥0) (eta : ℝ) (hc : ‖U.operators t0-P‖≤eta)
    (f : H) (hf : ‖f‖=1) (hPf : P f=f) :
    1-eta≤(inner ℂ f (U.operators t0 f)).re := by
  have hn := (U.operators t0-P).le_opNorm f
  have hh := re_inner_le_norm (𝕜:=ℂ) f ((P-U.operators t0) f)
  have he : (P-U.operators t0) f= -((U.operators t0-P) f) := by
    simp only [ContinuousLinearMap.sub_apply]; abel
  rw [hf,mul_one] at hn
  have hnorm : ‖(P-U.operators t0) f‖=‖(U.operators t0-P) f‖ := by rw [he,norm_neg]
  rw [hnorm,hf,one_mul] at hh
  have hs : (inner ℂ f ((P-U.operators t0) f)).re=1-(inner ℂ f (U.operators t0 f)).re := by
    simp only [ContinuousLinearMap.sub_apply,hPf,inner_sub_right,Complex.sub_re]
    have hself := norm_sq_eq_re_inner (𝕜:=ℂ) f
    change ‖f‖^2=(inner ℂ f f).re at hself
    rw [← hself,hf]; norm_num
  change (inner ℂ f ((P-U.operators t0) f)).re≤‖(U.operators t0-P) f‖ at hh
  rw [hs] at hh
  linarith

/-- Universal retained-unit lower bound, for EVERY t≥t0 and no finite-energy input. -/
theorem closure_retention_all_time (U : StrongSemigroup H) (L : H →ₗ.[ℂ] H)
    (hL : IsSelfAdjoint L) (hp : Positive L) (hg : U.generatorGraph=negativeGeneratorGraph L)
    (P : H →L[ℂ] H) (t0 : ℝ≥0) (h0 : 0<(t0:ℝ)) (eta : ℝ) (he : eta<1)
    (hc : ‖U.operators t0-P‖≤eta) (f : H) (hf : ‖f‖=1) (hPf : P f=f)
    (t : ℝ≥0) (ht : t0≤t) :
    (1-eta)^((t:ℝ)/(t0:ℝ))≤(inner ℂ f (U.operators t f)).re := by
  have hb := closure_retained_correlation U L hL hp hg P t0 eta hc f hf hPf
  exact (Real.rpow_le_rpow (by linarith) hb (div_nonneg t.property h0.le)).trans
    (supplied_correlation_power U L hL hp hg f hf t0 t h0 ht)

/-- Early-time exclusion follows monotonicity, also at the identity time. -/
theorem closure_retention_early (U : StrongSemigroup H) (L : H →ₗ.[ℂ] H)
    (hL : IsSelfAdjoint L) (hp : Positive L) (hg : U.generatorGraph=negativeGeneratorGraph L)
    (P : H →L[ℂ] H) (t0 : ℝ≥0) (eta : ℝ) (hc : ‖U.operators t0-P‖≤eta)
    (f : H) (hf : ‖f‖=1) (hPf : P f=f) (t : ℝ≥0) (ht : t≤t0) :
    1-eta≤(inner ℂ f (U.operators t f)).re :=
  (closure_retained_correlation U L hL hp hg P t0 eta hc f hf hPf).trans
    (supplied_correlation_antitone U L hL hp hg f t t0 ht)
end QuantitativeClosures.Completion.Unbounded
