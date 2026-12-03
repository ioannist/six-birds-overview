import QuantitativeClosures.Completion.Unbounded.EnergyCorrelation
import QuantitativeClosures.Completion.Unbounded.HeatInjectivity

noncomputable section
namespace QuantitativeClosures.Completion.Unbounded
set_option autoImplicit false
set_option maxHeartbeats 0
open scoped NNReal
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A numerical readout derived from the actual bounded resolvent norm.
Identification with the full unbounded spectral infimum is a separate bridge. -/
def resolventGap (B : H →L[ℂ] H) : ℝ := ‖B‖⁻¹ - 1

theorem resolvent_norm_pos [Nontrivial H] (B : H →L[ℂ] H) (hi : Function.Injective B) : 0 < ‖B‖ := by
  apply norm_pos_iff.mpr
  intro hz
  obtain ⟨f, hf⟩ := exists_ne (0 : H)
  apply hf
  apply hi
  simp [hz]

theorem resolventGap_nonnegative [Nontrivial H] (B : H →L[ℂ] H)
    (hi : Function.Injective B) (hn : ‖B‖ ≤ 1) : 0 ≤ resolventGap B := by
  have hb := resolvent_norm_pos B hi
  have he := one_div_le_one_div_of_le hb hn
  simp only [one_div, inv_one] at he
  exact sub_nonneg.mpr he

/-- The maximal spectral norm is an actual spectral point, without a unit
eigenvector or eigenbasis premise. -/
theorem resolvent_norm_mem_spectrum [Nontrivial H] (B : H →L[ℂ] H) (hp : B.IsPositive) :
    ‖B‖ ∈ spectrum ℝ B :=
  CStarAlgebra.norm_mem_spectrum_of_nonneg ((ContinuousLinearMap.nonneg_iff_isPositive B).mpr hp)

theorem heatProfile_norm_max [Nontrivial H] (B : H →L[ℂ] H) (hi : Function.Injective B)
    (hp : B.IsPositive) (hn : ‖B‖ ≤ 1) (t : ℝ≥0) (x : ℝ) (hx : x ∈ spectrum ℝ B) :
    ‖heatProfile (t : ℝ) x‖ ≤ Real.exp (-(t : ℝ)*resolventGap B) := by
  have hxb : x ≤ ‖B‖ := (Real.le_norm_self x).trans
    (IsometricContinuousFunctionalCalculus.norm_spectrum_le B hx hp.isSelfAdjoint)
  by_cases hz : x = 0
  · subst x
    simpa [heatProfile] using (Real.exp_pos (-(t : ℝ)*resolventGap B)).le
  have hxp : 0 < x := lt_of_le_of_ne (resolvent_spectrum_bounds B hp hn hx).1 (Ne.symm hz)
  have he := one_div_le_one_div_of_le hxp hxb
  simp only [one_div] at he
  have hr : resolventGap B ≤ x⁻¹-1 := sub_le_sub_right he 1
  simp only [heatProfile, if_neg hz, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hr (neg_nonpos.mpr t.property))

/-- Exact actual Hilbert norm of the constructed heat, including a spectral
infimum that is not an eigenvalue. No supplied norm profile is used. -/
theorem heatOperator_norm_gap [Nontrivial H] (B : H →L[ℂ] H) (hi : Function.Injective B)
    (hp : B.IsPositive) (hn : ‖B‖ ≤ 1) (t : ℝ≥0) :
    ‖heatOperator B t‖ = Real.exp (-(t : ℝ)*resolventGap B) := by
  by_cases ht : t = 0
  · simp [ht, ContinuousLinearMap.norm_id]
  apply le_antisymm
  · simp only [heatOperator, if_neg ht]
    exact norm_cfc_le (Real.exp_pos _).le (heatProfile_norm_max B hi hp hn t)
  · have hb := resolvent_norm_pos B hi
    have he := norm_apply_le_norm_cfc (heatProfile (t : ℝ)) B
      (resolvent_norm_mem_spectrum B hp) (heatOperator_continuous_profile B hp hn ht) hp.isSelfAdjoint
    simpa only [heatOperator, if_neg ht, heatProfile, if_neg hb.ne', Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), resolventGap] using he

/-- The earned heat norm and Jensen at physical time one derive the
protection upper bound on the resolvent gap readout. -/
theorem positiveSquareRoot_energy_gap [Nontrivial H] (L : H →ₗ.[ℂ] H)
    (hL : IsSelfAdjoint L) (hp : Positive L) (f : (positiveSquareRoot L hL hp).domain)
    (hu : ‖(f : H)‖ = 1) (delta : ℝ) (hd : 0 ≤ delta)
    (he : ‖positiveSquareRoot L hL hp f‖^2 ≤ delta) :
    resolventGap (resolvent L hL hp) ≤ delta := by
  have hj := positiveSquareRoot_energy_correlation L hL hp f hu delta hd he 1
  have hc := re_inner_le_norm (𝕜 := ℂ) (f : H) (heatOperator (resolvent L hL hp) 1 (f : H))
  have hn := (heatOperator (resolvent L hL hp) 1).le_opNorm (f : H)
  change (inner ℂ (f : H) (heatOperator (resolvent L hL hp) 1 (f : H))).re ≤
    ‖(f : H)‖*‖heatOperator (resolvent L hL hp) 1 (f : H)‖ at hc
  rw [hu, one_mul] at hc
  rw [hu, mul_one, heatOperator_norm_gap _ (resolvent_injective L hL hp)
    (resolvent_positive L hL hp) (resolvent_contraction L hL hp)] at hn
  have hbound : Real.exp (-delta) ≤ Real.exp (-resolventGap (resolvent L hL hp)) := by
    simpa using hj.trans (hc.trans hn)
  have he' := Real.exp_le_exp.mp hbound
  linarith

end QuantitativeClosures.Completion.Unbounded
