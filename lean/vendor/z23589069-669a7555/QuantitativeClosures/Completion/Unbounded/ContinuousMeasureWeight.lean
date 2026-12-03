import QuantitativeClosures.Completion.Unbounded.RootVectorMeasure
import QuantitativeClosures.Completion.Unbounded.ContinuousVectorCalculus

noncomputable section
namespace QuantitativeClosures.Completion.Unbounded
set_option autoImplicit false
set_option maxHeartbeats 0
open MeasureTheory
open scoped ENNReal
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def continuousWeightedMeasure (B : H →L[ℂ] H) (hB : IsSelfAdjoint B) (f : H)
    (u : C(spectrum ℝ B, ℝ)) : Measure (spectrum ℝ B) :=
  (boundedVectorMeasure B hB f).withDensity (fun x => ENNReal.ofReal ((u x)^2))

instance continuousWeightedMeasure_finite (B : H →L[ℂ] H) (hB : IsSelfAdjoint B) (f : H)
    (u : C(spectrum ℝ B, ℝ)) : IsFiniteMeasure (continuousWeightedMeasure B hB f u) := by
  apply isFiniteMeasure_withDensity
  apply ne_of_lt
  calc
    (∫⁻ (x : spectrum ℝ B), ENNReal.ofReal ((u x)^2) ∂boundedVectorMeasure B hB f) ≤
      (∫⁻ (x : spectrum ℝ B), ENNReal.ofReal (‖u‖^2) ∂boundedVectorMeasure B hB f) := by
      apply lintegral_mono
      intro x
      apply ENNReal.ofReal_le_ofReal
      have hb := u.norm_coe_le_norm x
      rw [Real.norm_eq_abs, abs_le] at hb
      nlinarith [norm_nonneg u]
    _ < ∞ := by
      rw [lintegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

theorem continuous_vector_weight_integral (B : H →L[ℂ] H) (hB : IsSelfAdjoint B)
    (f : H) (u k : C(spectrum ℝ B, ℝ)) :
    ∫ x, k x ∂boundedVectorMeasure B hB ((cfcHom hB) u f) =
      ∫ x, k x*(u x)^2 ∂boundedVectorMeasure B hB f := by
  rw [boundedVectorMeasure_integral]
  have hs : IsSelfAdjoint ((cfcHom hB) u) := cfcHom_predicate hB u
  have hsym := hs.isSymmetric f ((cfcHom hB) k ((cfcHom hB) u f))
  change inner ℂ ((cfcHom hB) u f) ((cfcHom hB) k ((cfcHom hB) u f)) =
    inner ℂ f ((cfcHom hB) u ((cfcHom hB) k ((cfcHom hB) u f))) at hsym
  rw [hsym]
  have he := boundedVectorMeasure_integral B hB f (u*k*u)
  rw [map_mul, map_mul] at he
  change (∫ x, u x*k x*u x ∂boundedVectorMeasure B hB f) =
    (inner ℂ f ((cfcHom hB) u ((cfcHom hB) k ((cfcHom hB) u f)))).re at he
  rw [← he]
  congr 1
  funext x
  ring

/-- RMK uniqueness earns weighting of the actual vector measure, including
its regularity and finite mass, rather than an assumed profile identity. -/
theorem boundedVectorMeasure_continuous_weight (B : H →L[ℂ] H) (hB : IsSelfAdjoint B)
    (f : H) (u : C(spectrum ℝ B, ℝ)) :
    boundedVectorMeasure B hB ((cfcHom hB) u f) = continuousWeightedMeasure B hB f u := by
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro k
  change (∫ x, k.toContinuousMap x ∂boundedVectorMeasure B hB ((cfcHom hB) u f)) = _
  rw [continuous_vector_weight_integral B hB f u k.toContinuousMap]
  unfold continuousWeightedMeasure
  rw [integral_withDensity_eq_integral_toReal_smul (u.continuous.pow 2).measurable.ennreal_ofReal
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x => by
    change k x*(u x)^2 = (ENNReal.ofReal ((u x)^2)).toReal • k x
    rw [ENNReal.toReal_ofReal (sq_nonneg (u x)), smul_eq_mul]
    exact mul_comm _ _)

end QuantitativeClosures.Completion.Unbounded
