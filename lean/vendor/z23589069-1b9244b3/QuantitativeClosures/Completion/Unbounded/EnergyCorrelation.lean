import QuantitativeClosures.Completion.Unbounded.GeneratorMeasure
import QuantitativeClosures.Completion.Unbounded.RootVectorMeasure
noncomputable section
namespace QuantitativeClosures.Completion.Unbounded
set_option autoImplicit false
open MeasureTheory
open scoped NNReal
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

instance originalGeneratorMeasure_finite (L : H →ₗ.[ℂ] H) (hL : IsSelfAdjoint L)
    (hp : Positive L) (f : H) : IsFiniteMeasure (originalGeneratorMeasure L hL hp f) :=
  generatorVectorMeasure_finite (resolvent L hL hp) (resolvent_selfAdjoint L hL hp) f
theorem exp_energy_tangent (t delta rate : ℝ) :
    Real.exp (-t*delta) * (1+t*delta-t*rate) ≤ Real.exp (-t*rate) := by
  have h := Real.add_one_le_exp (t*delta-t*rate)
  have hm := mul_le_mul_of_nonneg_left h (le_of_lt (Real.exp_pos (-t*delta)))
  rw [← Real.exp_add] at hm
  convert hm using 1 <;> congr 1 <;> ring

theorem measure_energy_jensen (mu : Measure ℝ) [IsFiniteMeasure mu]
    (hm : mu.real Set.univ = 1) (hI : Integrable (fun rate : ℝ => rate) mu)
    (t : ℝ≥0) (delta : ℝ) (hb : (∫ rate, rate ∂mu) ≤ delta)
    (he : Integrable (fun rate => Real.exp (-(t : ℝ)*rate)) mu) :
    Real.exp (-(t : ℝ)*delta) ≤ ∫ rate, Real.exp (-(t : ℝ)*rate) ∂mu := by
  have hlin : Integrable (fun rate : ℝ => 1+(t : ℝ)*delta-(t : ℝ)*rate) mu :=
    (integrable_const (1+(t : ℝ)*delta)).sub (hI.const_mul (t : ℝ))
  have hlow := integral_mono (hlin.const_mul (Real.exp (-(t : ℝ)*delta))) he
    (fun rate => exp_energy_tangent (t : ℝ) delta rate)
  rw [integral_const_mul, integral_sub (integrable_const _) (hI.const_mul _),
    integral_const, integral_const_mul, smul_eq_mul, hm, one_mul] at hlow
  have hnon : 0 ≤ (t : ℝ)*(delta-∫ rate, rate ∂mu) := mul_nonneg t.property (sub_nonneg.mpr hb)
  nlinarith [Real.exp_pos (-(t : ℝ)*delta)]

/-- The actual derived measure and its integrable first moment return Jensen
on the constructed root domain of the original graph. -/
theorem positiveSquareRoot_energy_correlation (L : H →ₗ.[ℂ] H) (hL : IsSelfAdjoint L)
    (hp : Positive L) (f : (positiveSquareRoot L hL hp).domain) (hu : ‖(f : H)‖ = 1)
    (delta : ℝ) (_hdelta : 0 ≤ delta) (hb : ‖positiveSquareRoot L hL hp f‖^2 ≤ delta)
    (t : ℝ≥0) : Real.exp (-delta*(t : ℝ)) ≤
      (inner ℂ (f : H) (heatOperator (resolvent L hL hp) t (f : H))).re := by
  have hm : (originalGeneratorMeasure L hL hp (f : H)).real Set.univ = 1 := by
    rw [originalGeneratorMeasure_mass, hu]
    norm_num
  have hmoment := positiveSquareRoot_moment L hL hp f
  have hbound : (∫ rate, rate ∂originalGeneratorMeasure L hL hp (f : H)) ≤ delta :=
    hmoment.2.trans_le hb
  have hj := measure_energy_jensen (originalGeneratorMeasure L hL hp (f : H)) hm hmoment.1 t delta hbound
    (originalGeneratorMeasure_heat_integrable L hL hp (f : H) t)
  rw [← originalGeneratorMeasure_correlation] at hj
  have he : -delta*(t : ℝ) = -(t : ℝ)*delta := by ring
  rwa [← he] at hj

/-- Zero form energy gives exact conservation for the constructed heat, with
an actual unit vector and no rate-at-infinity endpoint. -/
theorem positiveSquareRoot_zero_energy_conserved (L : H →ₗ.[ℂ] H) (hL : IsSelfAdjoint L)
    (hp : Positive L) (f : (positiveSquareRoot L hL hp).domain) (hu : ‖(f : H)‖ = 1)
    (hz : ‖positiveSquareRoot L hL hp f‖^2 ≤ 0) (t : ℝ≥0) :
    heatOperator (resolvent L hL hp) t (f : H) = (f : H) := by
  have hj := positiveSquareRoot_energy_correlation L hL hp f hu 0 le_rfl hz t
  simp only [zero_mul, neg_zero, Real.exp_zero] at hj
  have hn := (heatOperator (resolvent L hL hp) t).le_opNorm (f : H)
  have hc := heatOperator_contraction (resolvent L hL hp) (resolvent_positive L hL hp)
    (resolvent_contraction L hL hp) t
  rw [hu, mul_one] at hn
  have hb : ‖heatOperator (resolvent L hL hp) t (f : H)‖ ≤ 1 := hn.trans hc
  have hs := norm_sub_sq (𝕜 := ℂ) (f : H) (heatOperator (resolvent L hL hp) t (f : H))
  rw [hu] at hs
  change ‖(f : H)-heatOperator (resolvent L hL hp) t (f : H)‖^2 =
    1^2-2*(inner ℂ (f : H) (heatOperator (resolvent L hL hp) t (f : H))).re +
      ‖heatOperator (resolvent L hL hp) t (f : H)‖^2 at hs
  have he : ‖(f : H) - heatOperator (resolvent L hL hp) t (f : H)‖ = 0 := by
    nlinarith [norm_nonneg ((f : H)-heatOperator (resolvent L hL hp) t (f : H)),
      norm_nonneg (heatOperator (resolvent L hL hp) t (f : H))]
  exact (sub_eq_zero.mp (norm_eq_zero.mp he)).symm
end QuantitativeClosures.Completion.Unbounded
