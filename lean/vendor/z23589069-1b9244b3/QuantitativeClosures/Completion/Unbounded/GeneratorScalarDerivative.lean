import QuantitativeClosures.Completion.Unbounded.SecondMoment
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
namespace QuantitativeClosures.Completion.Unbounded
set_option autoImplicit false
set_option maxHeartbeats 1000000
open MeasureTheory Filter Topology
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The positive-time quotient; its value at zero is never used as a derivative. -/
def heatQuotient (t x : ℝ) : ℝ := (heatProfile t x-1)/t

theorem heatQuotient_tendsto (x : ℝ) (hx : x ≠ 0) :
    Tendsto (fun t : ℝ => heatQuotient t x) (𝓝[>] 0) (𝓝 (-spectralRate x)) := by
  have hd : HasDerivAt (fun t : ℝ => Real.exp (-t*(x⁻¹-1))) (-(x⁻¹-1)) 0 := by
    convert (((hasDerivAt_id (0 : ℝ)).neg.mul_const (x⁻¹-1)).exp) using 1 <;> simp
  simpa only [heatQuotient, heatProfile, if_neg hx, zero_add, neg_zero, zero_mul,
    Real.exp_zero, smul_eq_mul, div_eq_mul_inv, mul_comm, spectralRate] using
      hd.tendsto_slope_zero_right

theorem heatQuotient_error_bound {t x : ℝ} (ht : 0<t) (hx : x ∈ Set.Icc 0 1)
    (hz : x ≠ 0) :
    0 ≤ heatQuotient t x + spectralRate x ∧
      heatQuotient t x + spectralRate x ≤ spectralRate x := by
  have he := Real.add_one_le_exp (-t*(x⁻¹-1))
  have h1 := heatProfile_le_one ht.le hx
  simp only [heatQuotient, heatProfile, if_neg hz, spectralRate, if_neg hz] at *
  constructor
  · have hq : -(x⁻¹-1) ≤ (Real.exp (-t*(x⁻¹-1))-1)/t :=
      (le_div_iff₀ ht).mpr (by nlinarith [he])
    linarith
  · have hq : (Real.exp (-t*(x⁻¹-1))-1)/t ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h1) ht.le
    linarith

/-- Full right-filter pointwise convergence, ready for an integrable squared-rate dominator. -/
theorem heatQuotient_error_square_tendsto (x : ℝ) (hx : x ≠ 0) :
    Tendsto (fun t : ℝ => (heatQuotient t x + spectralRate x)^2) (𝓝[>] 0) (𝓝 0) := by
  convert ((heatQuotient_tendsto x hx).add_const (spectralRate x)).pow 2 using 1 <;> simp

end QuantitativeClosures.Completion.Unbounded
