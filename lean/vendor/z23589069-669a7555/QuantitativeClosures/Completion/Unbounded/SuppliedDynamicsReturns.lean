import QuantitativeClosures.Completion.Unbounded.SuppliedDynamicsDerivative
import QuantitativeClosures.Completion.Unbounded.GraphSpectrum

noncomputable section
namespace QuantitativeClosures.Completion.Unbounded
set_option autoImplicit false
set_option maxHeartbeats 1000000
open MeasureTheory
open scoped NNReal
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Actual spectral-infimum norm formula for the originally supplied dynamics. -/
theorem supplied_norm_spectral_gap [Nontrivial H] (U : StrongSemigroup H)
    (L : H →ₗ.[ℂ] H) (hL : IsSelfAdjoint L) (hp : Positive L)
    (hg : U.generatorGraph=negativeGeneratorGraph L) (t : ℝ≥0) :
    ‖U.operators t‖=Real.exp (-(t : ℝ)*sInf (realGraphSpectrum L)) := by
  rw [supplied_semigroup_eq_heat U L hL hp hg t]
  exact original_heat_norm_spectral_gap L hL hp t

/-- Both directions of the physical-time certificate, with the actual spectrum. -/
theorem supplied_certificate_iff [Nontrivial H] (U : StrongSemigroup H)
    (L : H →ₗ.[ℂ] H) (hL : IsSelfAdjoint L) (hp : Positive L)
    (hg : U.generatorGraph=negativeGeneratorGraph L) (t : ℝ≥0) (ht : 0<(t : ℝ))
    (rho : ℝ) (hr : 0<rho) :
    ‖U.operators t‖≤rho ↔ -Real.log rho/(t : ℝ)≤sInf (realGraphSpectrum L) := by
  rw [supplied_norm_spectral_gap U L hL hp hg t]
  rw [← Real.exp_log hr, Real.exp_le_exp]
  simp only [Real.log_exp]
  constructor
  · intro hc
    apply (div_le_iff₀ ht).mpr
    nlinarith
  · intro hc
    have he := (div_le_iff₀ ht).mp hc
    nlinarith

theorem supplied_zero_certificate_impossible [Nontrivial H] (U : StrongSemigroup H)
    (L : H →ₗ.[ℂ] H) (hL : IsSelfAdjoint L) (hp : Positive L)
    (hg : U.generatorGraph=negativeGeneratorGraph L) (t : ℝ≥0) : ¬ ‖U.operators t‖≤0 := by
  rw [supplied_norm_spectral_gap U L hL hp hg t]
  exact not_le_of_gt (Real.exp_pos _)

/-- Zero carrier uses an empty spectrum and vacuous vector returns, not finite empty infimum. -/
theorem supplied_zero_carrier [Subsingleton H] (U : StrongSemigroup H)
    (L : H →ₗ.[ℂ] H) (t : ℝ≥0) :
    graphSpectrum L=∅ ∧ (∀ f : H, U.operators t f=f) ∧ ‖U.operators t‖=0 := by
  refine ⟨zero_graphSpectrum L, fun _ => Subsingleton.elim _ _, ?_⟩
  have he : U.operators t=0 := Subsingleton.elim _ _
  rw [he, norm_zero]

/-- The actual derived rate measure represents the supplied dynamics. -/
theorem supplied_rate_correlation (U : StrongSemigroup H) (L : H →ₗ.[ℂ] H)
    (hL : IsSelfAdjoint L) (hp : Positive L)
    (hg : U.generatorGraph=negativeGeneratorGraph L) (f : H) (t : ℝ≥0) :
    (inner ℂ f (U.operators t f)).re=
      ∫ rate, Real.exp (-(t : ℝ)*rate) ∂originalGeneratorMeasure L hL hp f := by
  rw [supplied_semigroup_eq_heat U L hL hp hg t]
  exact originalGeneratorMeasure_correlation L hL hp f t

theorem supplied_root_energy_correlation (U : StrongSemigroup H) (L : H →ₗ.[ℂ] H)
    (hL : IsSelfAdjoint L) (hp : Positive L)
    (hg : U.generatorGraph=negativeGeneratorGraph L)
    (f : (positiveSquareRoot L hL hp).domain) (hu : ‖(f : H)‖=1)
    (delta : ℝ) (hd : 0≤delta) (he : ‖positiveSquareRoot L hL hp f‖^2≤delta) (t : ℝ≥0) :
    Real.exp (-delta*(t : ℝ))≤(inner ℂ (f : H) (U.operators t (f : H))).re := by
  rw [supplied_semigroup_eq_heat U L hL hp hg t]
  exact positiveSquareRoot_energy_correlation L hL hp f hu delta hd he t

theorem supplied_root_zero_energy_conserved (U : StrongSemigroup H) (L : H →ₗ.[ℂ] H)
    (hL : IsSelfAdjoint L) (hp : Positive L)
    (hg : U.generatorGraph=negativeGeneratorGraph L)
    (f : (positiveSquareRoot L hL hp).domain) (hu : ‖(f : H)‖=1)
    (he : ‖positiveSquareRoot L hL hp f‖^2≤0) (t : ℝ≥0) : U.operators t (f : H)=f := by
  rw [supplied_semigroup_eq_heat U L hL hp hg t]
  exact positiveSquareRoot_zero_energy_conserved L hL hp f hu he t

/-- Actual rate projections commute with the originally supplied physical dynamics. -/
theorem supplied_rateProjection_commute (U : StrongSemigroup H) (L : H →ₗ.[ℂ] H)
    (hL : IsSelfAdjoint L) (hp : Positive L)
    (hg : U.generatorGraph=negativeGeneratorGraph L)
    (A : Set ℝ) (hA : MeasurableSet A) (t : ℝ≥0) :
    Commute (rateProjection (resolvent L hL hp) (resolvent_selfAdjoint L hL hp) A hA)
      (U.operators t) := by
  rw [supplied_semigroup_eq_heat U L hL hp hg t]
  exact rateProjection_commute_heat _ (resolvent_positive L hL hp) (resolvent_contraction L hL hp) A hA t

/-- A separately supplied monotone target bridge is composed with the earned certificate. -/
theorem supplied_physical_target_return [Nontrivial H] {Y : Type*} [Preorder Y]
    (U : StrongSemigroup H) (L : H →ₗ.[ℂ] H) (hL : IsSelfAdjoint L) (hp : Positive L)
    (hg : U.generatorGraph=negativeGeneratorGraph L) (t : ℝ≥0) (ht : 0<(t : ℝ))
    (rho : ℝ) (hr : 0<rho) (hc : ‖U.operators t‖≤rho)
    (readout : ℝ → Y) (hm : Monotone readout) (actual : Y)
    (bridge : readout (sInf (realGraphSpectrum L))≤actual) :
    readout (-Real.log rho/(t : ℝ))≤actual :=
  (hm ((supplied_certificate_iff U L hL hp hg t ht rho hr).mp hc)).trans bridge

end QuantitativeClosures.Completion.Unbounded
