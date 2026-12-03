import SixBirdsNeedles.XiCore.Extension
import SixBirdsNeedles.XiCore.Bridges

/-! Exact information loss under an isometric carrier restriction. -/
noncomputable section
open scoped InnerProduct InnerProductSpace
namespace SixBirdsNeedles.XiCore
variable {𝕜 E E' F G : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup E'] [InnerProductSpace 𝕜 E'] [FiniteDimensional 𝕜 E']
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [FiniteDimensional 𝕜 G]
local instance SharpRestriction_complete_E : CompleteSpace E := FiniteDimensional.complete 𝕜 E
local instance SharpRestriction_complete_EPrime : CompleteSpace E' := FiniteDimensional.complete 𝕜 E'
local instance SharpRestriction_complete_F : CompleteSpace F := FiniteDimensional.complete 𝕜 F
local instance SharpRestriction_complete_G : CompleteSpace G := FiniteDimensional.complete 𝕜 G

omit [FiniteDimensional 𝕜 F] in
/-- The transported native kernel is exactly its intersection with the retained carrier. -/
theorem restriction_kernel_projection (U : E' →ₗᵢ[𝕜] E) (L : E →L[𝕜] F) :
    U.toContinuousLinearMap ∘L (L ∘L U.toContinuousLinearMap).ker.starProjection ∘L
      U.toContinuousLinearMap† = (L.ker ⊓ U.toContinuousLinearMap.range).starProjection := by
  ext x
  symm
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · refine ⟨?_, ⟨_, rfl⟩⟩
    exact (L ∘L U.toContinuousLinearMap).ker.starProjection_apply_mem _
  · rintro w ⟨hw, z, rfl⟩
    have hz : z ∈ (L ∘L U.toContinuousLinearMap).ker := hw
    change inner 𝕜 (x - U ((L ∘L U.toContinuousLinearMap).ker.starProjection
      ((U.toContinuousLinearMap†) x))) (U z) = 0
    have hi : inner 𝕜 x (U z) = inner 𝕜 ((U.toContinuousLinearMap†) x) z :=
      (U.toContinuousLinearMap.adjoint_inner_left z x).symm
    rw [inner_sub_left, hi, U.inner_map_map, ← inner_sub_left]
    exact (L ∘L U.toContinuousLinearMap).ker.starProjection_inner_eq_zero _ _ hz

/-- Sharp restriction formula in energy-normalized coordinates. -/
theorem sharp_restriction (U : E' →ₗᵢ[𝕜] E) (D : E →L[𝕜] G) (L : E →L[𝕜] F) :
    xi (D ∘L U.toContinuousLinearMap) (L ∘L U.toContinuousLinearMap) =
      D ∘L (L.ker ⊓ U.toContinuousLinearMap.range).starProjection ∘L D† := by
  rw [projection_identity]
  simp only [gram, residualMap, ContinuousLinearMap.adjoint_comp, adjoint_projection,
    ContinuousLinearMap.comp_assoc]
  rw [← ContinuousLinearMap.comp_assoc (L ∘L U.toContinuousLinearMap).ker.starProjection
    (L ∘L U.toContinuousLinearMap).ker.starProjection,
    Submodule.starProjection_comp_starProjection_of_le le_rfl]
  simpa only [ContinuousLinearMap.comp_assoc] using congrArg
    (fun T : E →L[𝕜] E => D ∘L T ∘L D†) (restriction_kernel_projection U L)

/-- A projected probe has the projection itself, rather than its square, in its Gram. -/
theorem gram_project (T : E →L[𝕜] G) (S : Submodule 𝕜 E) :
    gram (T ∘L S.starProjection) = T ∘L S.starProjection ∘L T† := by
  simp only [gram, ContinuousLinearMap.adjoint_comp, adjoint_projection,
    ContinuousLinearMap.comp_assoc]
  rw [← ContinuousLinearMap.comp_assoc S.starProjection S.starProjection,
    Submodule.starProjection_comp_starProjection_of_le le_rfl]

/-- Exact orthogonal information split; both terms are genuine probe Grams. -/
theorem gram_projection_split (T : E →L[𝕜] G) (S : Submodule 𝕜 E) :
    gram T = gram (T ∘L S.starProjection) + gram (T ∘L Sᗮ.starProjection) := by
  rw [gram_project, gram_project, Submodule.starProjection_orthogonal]
  simp only [ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp,
    ContinuousLinearMap.id_comp, gram]
  abel

/-- Preserving a probe Gram requires exactly its adjoint image, not the entire carrier. -/
theorem gram_project_eq_iff (T : E →L[𝕜] G) (S : Submodule 𝕜 E) :
    gram (T ∘L S.starProjection) = gram T ↔ T†.range ≤ S := by
  constructor
  · intro h y hy
    obtain ⟨z, rfl⟩ := hy
    apply (S.mem_iff_norm_starProjection _).mpr
    have he := congrArg (fun Q : G →L[𝕜] G => RCLike.re ⟪z, Q z⟫_𝕜) h
    simp only [gram_quadratic, ContinuousLinearMap.adjoint_comp, adjoint_projection,
      ContinuousLinearMap.comp_apply] at he
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he
  · intro h
    rw [gram_project]
    have hp : S.starProjection ∘L T† = T† := by
      ext z
      exact Submodule.starProjection_eq_self_iff.mpr (h ⟨z, rfl⟩)
    rw [hp]
    rfl

/-- Restriction of the carrier is projection of the unexplained target probe. -/
theorem restriction_as_projected_residual (U : E' →ₗᵢ[𝕜] E)
    (D : E →L[𝕜] G) (L : E →L[𝕜] F) :
    xi (D ∘L U.toContinuousLinearMap) (L ∘L U.toContinuousLinearMap) =
      gram (residualMap D L ∘L (L.ker ⊓ U.toContinuousLinearMap.range).starProjection) := by
  have hp : L.ker.starProjection ∘L (L.ker ⊓ U.toContinuousLinearMap.range).starProjection =
      (L.ker ⊓ U.toContinuousLinearMap.range).starProjection := by
    have hh := congrArg ContinuousLinearMap.adjoint
      (Submodule.starProjection_comp_starProjection_of_le
        (show L.ker ⊓ U.toContinuousLinearMap.range ≤ L.ker from inf_le_left))
    simpa only [ContinuousLinearMap.adjoint_comp, adjoint_projection] using hh
  rw [residualMap, ContinuousLinearMap.comp_assoc, hp, gram_project, sharp_restriction]

/-- The exact lost currency is another PSD residual Gram. -/
theorem restriction_loss (U : E' →ₗᵢ[𝕜] E) (D : E →L[𝕜] G) (L : E →L[𝕜] F) :
    xi D L - xi (D ∘L U.toContinuousLinearMap) (L ∘L U.toContinuousLinearMap) =
      gram (residualMap D L ∘L (L.ker ⊓ U.toContinuousLinearMap.range)ᗮ.starProjection) := by
  rw [restriction_as_projected_residual, projection_identity]
  exact sub_eq_iff_eq_add.mpr (by
    rw [gram_projection_split (residualMap D L) (L.ker ⊓ U.toContinuousLinearMap.range)]
    abel)

/-- Exact preservation iff the retained carrier contains every unexplained target direction. -/
theorem sharp_restriction_eq_iff (U : E' →ₗᵢ[𝕜] E) (D : E →L[𝕜] G) (L : E →L[𝕜] F) :
    xi (D ∘L U.toContinuousLinearMap) (L ∘L U.toContinuousLinearMap) = xi D L ↔
      (residualMap D L)†.range ≤ U.toContinuousLinearMap.range := by
  rw [restriction_as_projected_residual, projection_identity, gram_project_eq_iff, le_inf_iff]
  have h : (residualMap D L)†.range ≤ L.ker := by
    rintro x ⟨z, rfl⟩
    change ((D ∘L L.ker.starProjection)†) z ∈ L.ker
    rw [ContinuousLinearMap.adjoint_comp, adjoint_projection]
    exact L.ker.starProjection_apply_mem _
  exact and_iff_right h

end SixBirdsNeedles.XiCore
