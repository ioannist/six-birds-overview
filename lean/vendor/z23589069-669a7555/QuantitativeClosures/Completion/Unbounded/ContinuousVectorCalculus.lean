import QuantitativeClosures.Completion.Unbounded.VectorMeasure

noncomputable section
namespace QuantitativeClosures.Completion.Unbounded
set_option autoImplicit false
open MeasureTheory
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Actual continuous scalar L2 identity for the RMK measure. This is the
norm bridge needed by per-vector continuous approximation. -/
theorem continuous_vector_norm_identity (B : H →L[ℂ] H) (hB : IsSelfAdjoint B)
    (f : H) (h : ContinuousMap (spectrum ℝ B) ℝ) :
    ‖(cfcHom hB) h f‖^2 = ∫ x, (h x)^2 ∂boundedVectorMeasure B hB f := by
  have hs : IsSelfAdjoint ((cfcHom hB) h) := cfcHom_predicate hB h
  have hn := ((cfcHom hB) h).apply_norm_sq_eq_inner_adjoint_right f
  have hadj : ((cfcHom hB) h).adjoint = (cfcHom hB) h := hs.star_eq
  rw [hadj] at hn
  have hm := boundedVectorMeasure_integral B hB f (h*h)
  rw [map_mul] at hm
  change (∫ x, h x * h x ∂boundedVectorMeasure B hB f) =
    (inner ℂ f ((cfcHom hB) h ((cfcHom hB) h f))).re at hm
  rw [hn]
  simpa only [pow_two] using hm.symm

theorem continuous_vector_difference_norm (B : H →L[ℂ] H) (hB : IsSelfAdjoint B)
    (f : H) (h k : ContinuousMap (spectrum ℝ B) ℝ) :
    ‖(cfcHom hB) h f - (cfcHom hB) k f‖^2 =
      ∫ x, (h x - k x)^2 ∂boundedVectorMeasure B hB f := by
  have he := continuous_vector_norm_identity B hB f (h-k)
  simpa only [map_sub, ContinuousLinearMap.sub_apply, ContinuousMap.sub_apply] using he

theorem continuous_vector_square_integrable (B : H →L[ℂ] H) (hB : IsSelfAdjoint B)
    (f : H) (h : ContinuousMap (spectrum ℝ B) ℝ) :
    Integrable (fun x => (h x)^2) (boundedVectorMeasure B hB f) :=
  (h.continuous.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

end QuantitativeClosures.Completion.Unbounded
