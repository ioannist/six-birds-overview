import SixBirdsNeedles.XiCore.Pseudoinverse

noncomputable section
open scoped InnerProduct InnerProductSpace
namespace SixBirdsNeedles.XiCore
variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
local instance Gram_complete_E : CompleteSpace E := FiniteDimensional.complete 𝕜 E
local instance Gram_complete_F : CompleteSpace F := FiniteDimensional.complete 𝕜 F

/-- Response currency in energy-normalized coordinates. -/
def gram (T : E →L[𝕜] F) : F →L[𝕜] F := T ∘L T†

@[simp] theorem adjoint_gram (T : E →L[𝕜] F) : (gram T)† = gram T := by
  simp [gram, ContinuousLinearMap.adjoint_comp]

theorem ker_gram (T : E →L[𝕜] F) : (gram T).ker = T†.ker := by
  ext z
  change T ((T†) z) = 0 ↔ (T†) z = 0
  refine ⟨fun h => ?_, fun h => by rw [h, map_zero]⟩
  apply (inner_self_eq_zero (𝕜 := 𝕜)).mp
  rw [T.adjoint_inner_left, h, inner_zero_right]

theorem range_gram (T : E →L[𝕜] F) : (gram T).range = T.range := by
  have h : (gram T).rangeᗮ = T.rangeᗮ := by
    rw [ContinuousLinearMap.orthogonal_range, adjoint_gram, ker_gram,
      ContinuousLinearMap.orthogonal_range]
  have := congrArg (fun S : Submodule 𝕜 F => Sᗮ) h
  simpa using this

theorem adjoint_mem_ker_orthogonal (T : E →L[𝕜] F) (z : F) : (T†) z ∈ T.kerᗮ := by
  rw [ContinuousLinearMap.orthogonal_ker, Submodule.topologicalClosure_eq_self]
  exact ⟨z, rfl⟩

/-- The central projection identity, with the Gram inverse constructed rather than assumed. -/
theorem adjoint_pinv_gram_apply (T : E →L[𝕜] F) (x : E) :
    (T†) (pinv (gram T) (T x)) = T.kerᗮ.starProjection x := by
  apply eq_of_apply_eq_of_mem_ker_orthogonal T (adjoint_mem_ker_orthogonal T _)
    (T.kerᗮ.starProjection_apply_mem x)
  rw [apply_project_ker_orthogonal]
  change gram T (pinv (gram T) (T x)) = T x
  rw [apply_pinv]
  apply Submodule.starProjection_eq_self_iff.mpr
  rw [range_gram]
  exact ⟨x, rfl⟩

theorem adjoint_pinv_gram (T : E →L[𝕜] F) :
    T† ∘L pinv (gram T) ∘L T = T.kerᗮ.starProjection :=
  ContinuousLinearMap.ext (adjoint_pinv_gram_apply T)

/-- Inverse Gram currency is exactly the squared norm of the minimum lift. -/
theorem minimum_spend_gram (T : E →L[𝕜] F) {z : F} (hz : z ∈ T.range) :
    RCLike.re ⟪z, pinv (gram T) z⟫_𝕜 = ‖pinv T z‖ ^ 2 := by
  obtain ⟨x, rfl⟩ := hz
  change RCLike.re (inner 𝕜 (T x) (pinv (gram T) (T x))) = ‖pinv T (T x)‖ ^ 2
  rw [← T.adjoint_inner_right x (pinv (gram T) (T x)), adjoint_pinv_gram_apply, pinv_apply]
  have h := T.kerᗮ.re_inner_starProjection_eq_normSq x
  rw [inner_re_symm] at h
  simpa only [Submodule.starProjection_apply, Submodule.coe_norm] using h

theorem adjoint_pinv_gram_eq_pinv (T : E →L[𝕜] F) :
    T† ∘L pinv (gram T) = pinv T := by
  ext z
  apply eq_of_apply_eq_of_mem_ker_orthogonal T (adjoint_mem_ker_orthogonal T _)
    (pinv_mem_ker_orthogonal T _)
  change gram T (pinv (gram T) z) = T (pinv T z)
  rw [apply_pinv, apply_pinv]
  exact congrArg (fun S : Submodule 𝕜 F => S.starProjection z) (range_gram T)

@[simp] theorem adjoint_inverse_gram (T : E →L[𝕜] F) :
    (pinv (gram T))† = pinv (gram T) := by
  rw [← pinv_adjoint, adjoint_gram]

/-- True inverse currency factorization, including singular audit forms. -/
theorem pinv_gram (T : E →L[𝕜] F) : pinv (gram T) = gram ((pinv T)†) := by
  have ht : pinv (gram T) ∘L T = (pinv T)† := by
    have h := congrArg ContinuousLinearMap.adjoint (adjoint_pinv_gram_eq_pinv T)
    simpa using h
  symm
  rw [gram, ContinuousLinearMap.adjoint_adjoint, ← ht, ContinuousLinearMap.comp_assoc]
  have hp : T ∘L pinv T = gram T ∘L pinv (gram T) := by
    rw [comp_pinv, comp_pinv]
    exact congrArg (fun S : Submodule 𝕜 F => S.starProjection) (range_gram T).symm
  rw [hp, penrose_two]

end SixBirdsNeedles.XiCore
