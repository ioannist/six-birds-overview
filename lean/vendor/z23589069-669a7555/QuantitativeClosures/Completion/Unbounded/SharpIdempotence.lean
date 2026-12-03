import QuantitativeClosures.Completion.Unbounded.SemigroupCalculus
import QuantitativeClosures.Completion.Unbounded.ProjectionSpectrumClosure
noncomputable section
namespace QuantitativeClosures.Completion.Unbounded
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Actual two-band spectrum for a positive contraction near a noncommuting projection. -/
theorem near_projection_spectrum_bands (T P : H →L[ℂ] H) (hT : T.IsPositive) (hn : ‖T‖≤1)
    (hP : IsSelfAdjoint P) (hi : IsIdempotentElem P) (eta : ℝ) (heta : 0≤eta)
    (hc : ‖T-P‖≤eta) (x : ℝ) (hx : x∈spectrum ℝ T) :
    x∈Set.Icc 0 eta ∨ x∈Set.Icc (1-eta) 1 := by
  have hb := resolvent_spectrum_bounds T hT hn hx
  by_cases hxe : x≤eta
  · exact Or.inl ⟨hb.1,hxe⟩
  · have hlow : 1-eta≤x := by
      by_contra h
      exact near_projection_spectral_exclusion T P hP hi eta heta hc x
        (lt_of_not_ge hxe) (lt_of_not_ge h) hx
    exact Or.inr ⟨hlow,hb.2⟩

/-- Sharp eta*(1-eta) actual CFC norm bound; no P-T commutation or finite spectrum premise. -/
theorem near_projection_sharp_idempotence (T P : H →L[ℂ] H) (hT : T.IsPositive) (hn : ‖T‖≤1)
    (hP : IsSelfAdjoint P) (hi : IsIdempotentElem P) (eta : ℝ) (heta : 0≤eta) (hehalf : eta<1/2)
    (hc : ‖T-P‖≤eta) : ‖T*T-T‖≤eta*(1-eta) := by
  have he : cfc (fun x : ℝ => x*x-x) T=T*T-T := by
    rw [cfc_sub (fun x : ℝ => x*x) (fun x : ℝ => x) T (by fun_prop) continuousOn_id,
      cfc_mul (fun x : ℝ => x) (fun x : ℝ => x) T continuousOn_id continuousOn_id,
      cfc_id' ℝ T hT.isSelfAdjoint]
  rw [← he]
  apply norm_cfc_le (mul_nonneg heta (by linarith : 0≤1-eta))
  intro x hx
  have hb := resolvent_spectrum_bounds T hT hn hx
  have hx0 := hb.1
  have hx1 := hb.2
  have hnon : x*x-x≤0 := by nlinarith
  rw [Real.norm_eq_abs,abs_of_nonpos hnon]
  rcases near_projection_spectrum_bands T P hT hn hP hi eta heta hc x hx with hleft | hright
  · have hxeta := hleft.2
    have hprod := mul_nonneg (sub_nonneg.mpr hleft.2) (show 0≤1-eta-x by linarith)
    nlinarith
  · have hxeta := hright.1
    have hprod := mul_nonneg (show 0≤eta-(1-x) by linarith [hright.1])
      (show 0≤1-eta-(1-x) by linarith [hright.1])
    nlinarith
end QuantitativeClosures.Completion.Unbounded
