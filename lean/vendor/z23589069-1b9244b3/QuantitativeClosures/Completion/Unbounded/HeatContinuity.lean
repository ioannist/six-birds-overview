import QuantitativeClosures.Completion.Unbounded.OriginalGeneratorDomain
import QuantitativeClosures.Completion.Unbounded.RateProjectionReturn

noncomputable section
namespace QuantitativeClosures.Completion.Unbounded
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Filter Topology
open scoped NNReal
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem heatOperator_increment_bound (B : H →L[ℂ] H) (hp : B.IsPositive) (hn : ‖B‖ ≤ 1)
    (f : H) (s t : ℝ≥0) (hst : s ≤ t) :
    ‖heatOperator B t f-heatOperator B s f‖ ≤ ‖heatOperator B (t-s) f-f‖ := by
  have he : heatOperator B t f-heatOperator B s f =
      heatOperator B s (heatOperator B (t-s) f-f) := by
    rw [map_sub, ← ContinuousLinearMap.mul_apply, ← heatOperator_mul B hp hn,
      add_tsub_cancel_of_le hst]
  rw [he]
  exact ((heatOperator B s).le_opNorm _).trans (by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (heatOperator_contraction B hp hn s) (norm_nonneg (heatOperator B (t-s) f-f)))

theorem heatOperator_difference_bound (B : H →L[ℂ] H) (hp : B.IsPositive) (hn : ‖B‖ ≤ 1)
    (f : H) (s t : ℝ≥0) :
    ‖heatOperator B t f-heatOperator B s f‖ ≤ ‖heatOperator B (max t s-min t s) f-f‖ := by
  rcases le_total s t with hst | hts
  · simpa only [max_eq_left hst, min_eq_right hst] using heatOperator_increment_bound B hp hn f s t hst
  · simpa only [norm_sub_rev, max_eq_right hts, min_eq_left hts] using heatOperator_increment_bound B hp hn f t s hts

/-- Every orbit is continuous at every nonnegative physical time, without operator-norm continuity. -/
theorem heatOperator_strong_continuous (B : H →L[ℂ] H) (hi : Function.Injective B)
    (hp : B.IsPositive) (hn : ‖B‖ ≤ 1) (f : H) :
    Continuous (fun t : ℝ≥0 => heatOperator B t f) := by
  apply continuous_iff_continuousAt.mpr
  intro s
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hd : Tendsto (fun t : ℝ≥0 => max t s-min t s) (𝓝 s) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ≥0 => max t s-min t s) :=
      (continuous_id.max continuous_const).sub (continuous_id.min continuous_const)
    simpa only [max_self, min_self, tsub_self] using hc.continuousAt.tendsto (x := s)
  have hz := ((heatOperator_strong_zero B hi hp hn f).comp hd).sub_const f
  have hnorm : Tendsto (fun t : ℝ≥0 => ‖heatOperator B (max t s-min t s) f-f‖) (𝓝 s) (𝓝 0) := by
    simpa only [sub_self, norm_zero] using hz.norm
  exact squeeze_zero (fun _ => norm_nonneg _) (fun t => heatOperator_difference_bound B hp hn f s t) hnorm

/-- Heat preserves the original unbounded domain and commutes with its action there. -/
theorem original_heat_domain_return (L : H →ₗ.[ℂ] H) (hL : IsSelfAdjoint L)
    (hp : Positive L) (t : ℝ) (f : L.domain) :
    ∃ hf : heatReal (resolvent L hL hp) t (f : H) ∈ L.domain,
      L ⟨heatReal (resolvent L hL hp) t (f : H),hf⟩ = heatReal (resolvent L hL hp) t (L f) := by
  have he := commute_generator_domain_return (resolvent L hL hp) (resolvent_injective L hL hp)
    (heatReal (resolvent L hL hp) t) (heatReal_commute _ t)
  rw [generatorOf_resolvent L hL hp] at he
  exact he f

end QuantitativeClosures.Completion.Unbounded
