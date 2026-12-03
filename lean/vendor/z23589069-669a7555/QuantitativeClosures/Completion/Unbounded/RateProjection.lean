import QuantitativeClosures.Completion.Unbounded.RealBorelProperties
import QuantitativeClosures.Completion.Unbounded.RealBorelProducts

noncomputable section
namespace QuantitativeClosures.Completion.Unbounded
set_option autoImplicit false
set_option maxHeartbeats 0
open MeasureTheory
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem continuousVector_scalar_intertwine (B : H →L[ℂ] H) (hB : IsSelfAdjoint B)
    (f : H) (u : C(spectrum ℝ B, ℝ)) (v : Lp ℝ 2 (boundedVectorMeasure B hB f)) :
    (cfcHom hB) u (scalarVectorExtension B hB f v) =
      scalarVectorExtension B hB f
        (scalarL2Multiplier (boundedVectorMeasure B hB f) u u.continuous.measurable
          ‖u‖ (norm_nonneg u) (fun x => u.norm_coe_le_norm x) v) := by
  exact (continuousScalarMap_dense B hB f).induction_on v
    (isClosed_eq (by fun_prop) (by fun_prop)) (fun k => by
      rw [scalarVectorExtension_continuous]
      change (cfcHom hB) u ((cfcHom hB) k f) = scalarVectorExtension B hB f
        (scalarL2Multiplier (boundedVectorMeasure B hB f) u u.continuous.measurable
          ‖u‖ (norm_nonneg u) (fun x => u.norm_coe_le_norm x)
          (ContinuousMap.toLp 2 (boundedVectorMeasure B hB f) ℝ k))
      rw [scalarL2Multiplier_continuous]
      change _ = scalarVectorExtension B hB f (continuousScalarMap B hB f (u*k))
      rw [scalarVectorExtension_continuous, map_mul]
      rfl)

theorem realBorelOperator_commute_continuous (B : H →L[ℂ] H) (hB : IsSelfAdjoint B)
    (h : spectrum ℝ B → ℝ) (hm : Measurable h) (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ x, ‖h x‖ ≤ M) (u : C(spectrum ℝ B, ℝ)) :
    Commute (realBorelOperator B hB h hm M hM hb) ((cfcHom hB) u) := by
  change realBorelOperator B hB h hm M hM hb * (cfcHom hB) u =
    (cfcHom hB) u * realBorelOperator B hB h hm M hM hb
  ext f
  change realBorelValue B hB h hm M hb ((cfcHom hB) u f) =
    (cfcHom hB) u (scalarVectorExtension B hB f ((boundedBorel_memLp B hB f h hm M hb).toLp h))
  rw [realBorelValue_continuous_product, continuousVector_scalar_intertwine]

/-- Original rate-set indicator with an explicit zero-point convention. -/
def rateIndicator (B : H →L[ℂ] H) (A : Set ℝ) : spectrum ℝ B → ℝ :=
  fun x => A.indicator (fun _ => 1) (spectralRate x.1)

theorem rateIndicator_measurable (B : H →L[ℂ] H) (A : Set ℝ) (hA : MeasurableSet A) :
    Measurable (rateIndicator B A) :=
  (measurable_const.indicator hA).comp (spectralRate_measurable.comp measurable_subtype_coe)

theorem rateIndicator_bound (B : H →L[ℂ] H) (A : Set ℝ) : ∀ x, ‖rateIndicator B A x‖ ≤ 1 := by
  intro x
  unfold rateIndicator
  by_cases hx : spectralRate x.1 ∈ A <;> simp [hx]

/-- Indicator calculus on the original Hilbert carrier, not a supplied
commuting projection. -/
def rateProjection (B : H →L[ℂ] H) (hB : IsSelfAdjoint B) (A : Set ℝ) (hA : MeasurableSet A) : H →L[ℂ] H :=
  realBorelOperator B hB (rateIndicator B A) (rateIndicator_measurable B A hA)
    1 zero_le_one (rateIndicator_bound B A)

theorem rateProjection_selfAdjoint (B : H →L[ℂ] H) (hB : IsSelfAdjoint B)
    (A : Set ℝ) (hA : MeasurableSet A) : IsSelfAdjoint (rateProjection B hB A hA) :=
  realBorelOperator_selfAdjoint B hB _ _ _ _ _

theorem rateProjection_idempotent (B : H →L[ℂ] H) (hB : IsSelfAdjoint B)
    (A : Set ℝ) (hA : MeasurableSet A) : IsIdempotentElem (rateProjection B hB A hA) := by
  have hi : (fun x => rateIndicator B A x * rateIndicator B A x) = rateIndicator B A := by
    funext x
    unfold rateIndicator
    by_cases hx : spectralRate x.1 ∈ A <;> simp [hx]
  change rateProjection B hB A hA * rateProjection B hB A hA = rateProjection B hB A hA
  unfold rateProjection
  rw [realBorelOperator_mul]
  simp only [hi, one_mul]

theorem rateProjection_closed_range (B : H →L[ℂ] H) (hB : IsSelfAdjoint B)
    (A : Set ℝ) (hA : MeasurableSet A) : IsClosed ((rateProjection B hB A hA).range : Set H) :=
  ContinuousLinearMap.IsIdempotentElem.isClosed_range (rateProjection_idempotent B hB A hA)

/-- The indicator operator is the actual orthogonal projection onto its
closed range, with native range/projection types. -/
theorem rateProjection_orthogonal (B : H →L[ℂ] H) (hB : IsSelfAdjoint B)
    (A : Set ℝ) (hA : MeasurableSet A) :
    ∃ h : (rateProjection B hB A hA).range.HasOrthogonalProjection,
      letI := h; rateProjection B hB A hA = (rateProjection B hB A hA).range.starProjection := by
  have hs : (rateProjection B hB A hA).toLinearMap.IsSymmetricProjection :=
    ⟨ContinuousLinearMap.IsIdempotentElem.toLinearMap (rateProjection_idempotent B hB A hA), (rateProjection_selfAdjoint B hB A hA).isSymmetric⟩
  obtain ⟨h, he⟩ := LinearMap.isSymmetricProjection_iff_eq_coe_starProjection_range.mp hs
  refine ⟨h, ?_⟩
  ext x
  exact congrArg (fun T : H →ₗ[ℂ] H => T x) he

end QuantitativeClosures.Completion.Unbounded
