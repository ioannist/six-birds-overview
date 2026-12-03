import SixBirdsNeedles.XiCore.Residual
import Mathlib.Analysis.Normed.Operator.Extend

/-! Contractive Douglas factorization on Hilbert spaces, with no finite-dimensional
or closed-range assumption. The factor is constructed on the closure of the source range. -/
noncomputable section
open scoped InnerProduct InnerProductSpace
namespace SixBirdsNeedles.MainCore
open XiCore
variable {𝕜 E F G : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [CompleteSpace G]

/-- Restrict the codomain to the closure of the represented range. -/
def closureRangeMap (W : E →L[𝕜] F) : E →ₗ[𝕜] W.range.topologicalClosure :=
  W.toLinearMap.codRestrict W.range.topologicalClosure
    (fun x => W.range.le_topologicalClosure ⟨x, rfl⟩)

omit [CompleteSpace E] [CompleteSpace F] in
theorem closureRangeMap_dense (W : E →L[𝕜] F) : DenseRange (closureRangeMap W) := by
  change DenseRange (Set.inclusion subset_closure ∘ Set.rangeFactorization W)
  exact ((denseRange_inclusion_iff subset_closure).2 (Set.Subset.refl _)).comp
    Set.rangeFactorization_surjective.denseRange (continuous_inclusion subset_closure)

/-- Extend the dominated map from range W to its closure, then project onto that closure. -/
def douglasFactor (V : E →L[𝕜] G) (W : E →L[𝕜] F) : F →L[𝕜] G :=
  (V.toLinearMap.extendOfNorm (closureRangeMap W)) ∘L W.range.topologicalClosure.orthogonalProjection

omit [CompleteSpace E] in
/-- The norm-domination premise constructs a bounded factor, not merely a kernel inclusion. -/
theorem douglasFactor_apply (V : E →L[𝕜] G) (W : E →L[𝕜] F)
    (h : ∀ x, ‖V x‖ ≤ ‖W x‖) (x : E) : douglasFactor V W (W x) = V x := by
  have hnorm : ∃ c : ℝ, ∀ x, ‖V.toLinearMap x‖ ≤ c * ‖closureRangeMap W x‖ :=
    ⟨1, by simpa using h⟩
  have hp : W.range.topologicalClosure.orthogonalProjection (W x) = closureRangeMap W x :=
    W.range.topologicalClosure.orthogonalProjection_mem_subspace_eq_self (closureRangeMap W x)
  change V.toLinearMap.extendOfNorm (closureRangeMap W)
    (W.range.topologicalClosure.orthogonalProjection (W x)) = V x
  rw [hp]
  exact LinearMap.extendOfNorm_eq (closureRangeMap_dense W) hnorm x

omit [CompleteSpace E] in
/-- The constructed factor has norm at most one. -/
theorem douglasFactor_norm (V : E →L[𝕜] G) (W : E →L[𝕜] F)
    (h : ∀ x, ‖V x‖ ≤ ‖W x‖) : ‖douglasFactor V W‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro y
  have he := LinearMap.norm_extendOfNorm_apply_le (f := V.toLinearMap)
    (e := closureRangeMap W) (closureRangeMap_dense W) 1 (by simpa using h)
    (W.range.topologicalClosure.orthogonalProjection y)
  calc
    ‖douglasFactor V W y‖ ≤ ‖W.range.topologicalClosure.orthogonalProjection y‖ := by
      simpa only [one_mul] using he
    _ ≤ 1 * ‖y‖ := by simpa only [one_mul] using
      W.range.topologicalClosure.norm_orthogonalProjection_apply_le y

/-- Domination of squared responses is equivalent to pointwise norm domination. -/
theorem adjoint_gram_domination_iff (V : E →L[𝕜] G) (W : E →L[𝕜] F) :
    Loewner (V† ∘L V) (W† ∘L W) ↔ ∀ x, ‖V x‖ ≤ ‖W x‖ := by
  simp only [Loewner, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    inner_self_eq_norm_sq_to_K]
  simp only [← RCLike.ofReal_pow, RCLike.ofReal_re]
  exact forall_congr' fun x => sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)

/-- Full bounded-Hilbert-space Douglas equivalence, including nonclosed ranges. -/
theorem douglas_domination (V : E →L[𝕜] G) (W : E →L[𝕜] F) :
    Loewner (V† ∘L V) (W† ∘L W) ↔ ∃ T : F →L[𝕜] G, ‖T‖ ≤ 1 ∧ V = T ∘L W := by
  rw [adjoint_gram_domination_iff]
  constructor
  · intro h
    refine ⟨douglasFactor V W, douglasFactor_norm V W h, ?_⟩
    ext x
    exact (douglasFactor_apply V W h x).symm
  · rintro ⟨T, hT, rfl⟩ x
    calc
      ‖(T ∘L W) x‖ ≤ ‖T‖ * ‖W x‖ := T.le_opNorm (W x)
      _ ≤ 1 * ‖W x‖ := mul_le_mul_of_nonneg_right hT (norm_nonneg (W x))
      _ = ‖W x‖ := one_mul _

end SixBirdsNeedles.MainCore
