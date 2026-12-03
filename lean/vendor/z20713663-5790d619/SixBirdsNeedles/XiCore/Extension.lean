import SixBirdsNeedles.XiCore.DataProcessing
import Mathlib.Analysis.InnerProductSpace.ProdL2

noncomputable section
open scoped InnerProduct InnerProductSpace
namespace SixBirdsNeedles.XiCore
variable {𝕜 E F G H : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [FiniteDimensional 𝕜 G]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [FiniteDimensional 𝕜 H]
local instance Extension_complete_E : CompleteSpace E := FiniteDimensional.complete 𝕜 E
local instance Extension_complete_F : CompleteSpace F := FiniteDimensional.complete 𝕜 F
local instance Extension_complete_G : CompleteSpace G := FiniteDimensional.complete 𝕜 G
local instance Extension_complete_H : CompleteSpace H := FiniteDimensional.complete 𝕜 H

/-- The actual joint probe, with the Hilbert direct-sum norm on its response space. -/
def joint (L : E →L[𝕜] F) (M : E →L[𝕜] H) : E →L[𝕜] WithLp 2 (F × H) :=
  (WithLp.prodContinuousLinearEquiv 2 𝕜 F H).symm.toContinuousLinearMap ∘L L.prod M

omit [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F] [FiniteDimensional 𝕜 H] in
theorem ker_joint (L : E →L[𝕜] F) (M : E →L[𝕜] H) :
    (joint L M).ker = L.ker ⊓ M.ker := by
  ext x
  change (WithLp.prodContinuousLinearEquiv 2 𝕜 F H).symm (L x, M x) = 0 ↔ _
  rw [map_eq_zero_iff _ (WithLp.prodContinuousLinearEquiv 2 𝕜 F H).symm.injective]
  simp

/-- Orthogonal projections commute in the residual-conditioning geometry. -/
theorem projection_comp_of_orthogonal_le (S T : Submodule 𝕜 E) (h : Sᗮ ≤ T) :
    S.starProjection ∘L T.starProjection = (S ⊓ T).starProjection := by
  ext x
  symm
  apply Submodule.eq_starProjection_of_mem_orthogonal
  · refine ⟨S.starProjection_apply_mem _, ?_⟩
    have ht := T.starProjection_apply_mem x
    have hs := h (S.sub_starProjection_mem_orthogonal (T.starProjection x))
    convert T.sub_mem ht hs using 1
    abel
  · have h1 : x - T.starProjection x ∈ (S ⊓ T)ᗮ :=
      Submodule.orthogonal_le inf_le_right (T.sub_starProjection_mem_orthogonal x)
    have h2 : T.starProjection x - S.starProjection (T.starProjection x) ∈ (S ⊓ T)ᗮ :=
      Submodule.orthogonal_le inf_le_left (S.sub_starProjection_mem_orthogonal _)
    convert (S ⊓ T)ᗮ.add_mem h1 h2 using 1
    simp

omit [FiniteDimensional 𝕜 F] [FiniteDimensional 𝕜 H] in
theorem kernel_inf_residual (L : E →L[𝕜] F) (M : E →L[𝕜] H) :
    L.ker ⊓ (residualMap M L).ker = L.ker ⊓ M.ker := by
  ext x
  change (x ∈ L.ker ∧ M (L.ker.starProjection x) = 0) ↔ (x ∈ L.ker ∧ M x = 0)
  constructor <;> rintro ⟨hx, hm⟩ <;>
    simpa only [Submodule.starProjection_eq_self_iff.mpr hx] using And.intro hx hm

omit [FiniteDimensional 𝕜 G] [FiniteDimensional 𝕜 F] [FiniteDimensional 𝕜 H] in
theorem residual_conditioning (D : E →L[𝕜] G) (L : E →L[𝕜] F) (M : E →L[𝕜] H) :
    residualMap (residualMap D L) (residualMap M L) = residualMap D (joint L M) := by
  have h : L.kerᗮ ≤ (residualMap M L).ker := by
    intro x hx
    change M (L.ker.starProjection x) = 0
    rw [(Submodule.starProjection_apply_eq_zero_iff (K := L.ker)).mpr hx, map_zero]
  change (D ∘L L.ker.starProjection) ∘L (residualMap M L).ker.starProjection =
    D ∘L (joint L M).ker.starProjection
  rw [ContinuousLinearMap.comp_assoc, projection_comp_of_orthogonal_le _ _ h]
  congr 1
  apply congrArg (fun S : Submodule 𝕜 E => S.starProjection)
  rw [kernel_inf_residual, ker_joint]

/-- Conditioning on L and then on the genuinely new part of M equals joint conditioning. -/
theorem iterated_residual (D : E →L[𝕜] G) (L : E →L[𝕜] F) (M : E →L[𝕜] H) :
    xi D (joint L M) = xi (residualMap D L) (residualMap M L) := by
  simp only [projection_identity, residual_conditioning]

/-- Conditional cross currency, written in the manuscript's original Schur form. -/
def conditionalCross (D : E →L[𝕜] G) (M : E →L[𝕜] H) (L : E →L[𝕜] F) : H →L[𝕜] G :=
  D ∘L M† - decoder D L ∘L L ∘L M†

omit [FiniteDimensional 𝕜 G] in
theorem conditionalCross_eq (D : E →L[𝕜] G) (M : E →L[𝕜] H) (L : E →L[𝕜] F) :
    conditionalCross D M L = residualMap D L ∘L (residualMap M L)† := by
  have hp : L.ker.starProjection ∘L L.ker.starProjection = L.ker.starProjection :=
    Submodule.starProjection_comp_starProjection_of_le le_rfl
  rw [conditionalCross, ← ContinuousLinearMap.comp_assoc (decoder D L),
    ← ContinuousLinearMap.sub_comp, ← residual_eq_sub_decoder]
  simp only [residualMap, ContinuousLinearMap.adjoint_comp, adjoint_projection,
    ContinuousLinearMap.comp_assoc]
  rw [← ContinuousLinearMap.comp_assoc L.ker.starProjection L.ker.starProjection, hp]

/-- Exact Schur chain rule with singular conditional blocks allowed. -/
theorem chain_rule (D : E →L[𝕜] G) (L : E →L[𝕜] F) (M : E →L[𝕜] H) :
    xi D (joint L M) = xi D L -
      conditionalCross D M L ∘L pinv (xi M L) ∘L (conditionalCross D M L)† := by
  rw [iterated_residual, xi, conditionalCross_eq]
  simp only [decoder, projection_identity, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.comp_assoc]

theorem extension_monotone (D : E →L[𝕜] G) (L : E →L[𝕜] F) (M : E →L[𝕜] H) :
    Loewner (xi D (joint L M)) (xi D L) := by
  rw [iterated_residual, projection_identity D L]
  simpa using optimal_residual_le (residualMap D L) (residualMap M L) 0

theorem same_family_saturation (D : E →L[𝕜] G) (L : E →L[𝕜] F) (B : F →L[𝕜] H) :
    xi D (joint L (B ∘L L)) = xi D L := by
  apply xi_eq_of_ker_eq
  rw [ker_joint, inf_eq_left]
  intro x hx
  change B (L x) = 0
  change L x = 0 at hx
  simp [hx]

/-- The added probes reduce the target residual precisely when they couple to the
remaining target directions. Native novelty alone is not enough. -/
theorem extension_equality_iff (D : E →L[𝕜] G) (L : E →L[𝕜] F) (M : E →L[𝕜] H) :
    xi D (joint L M) = xi D L ↔ conditionalCross D M L = 0 := by
  rw [iterated_residual, projection_identity D L, conditionalCross_eq]
  let X := residualMap D L
  let Y := residualMap M L
  change xi X Y = gram X ↔ X ∘L Y† = 0
  constructor
  · intro h
    have hd := currency_decomposition X Y
    rw [← gram_comp, h] at hd
    have hz : gram (decoder X Y ∘L Y) = 0 := add_eq_right.mp hd.symm
    have hm := (gram_eq_zero_iff _).mp hz
    have hp : Y.kerᗮ.starProjection ∘L Y† = Y† := by
      rw [Submodule.starProjection_orthogonal, ContinuousLinearMap.sub_comp,
        ContinuousLinearMap.id_comp, kernel_projection_comp_adjoint, sub_zero]
    have hc : (decoder X Y ∘L Y) ∘L Y† = X ∘L Y† := by
      rw [decoder_comp, ContinuousLinearMap.comp_assoc, hp]
    rw [hm, ContinuousLinearMap.zero_comp] at hc
    exact hc.symm
  · intro h
    simp only [xi, decoder, ContinuousLinearMap.comp_assoc]
    have hd : decoder X Y = 0 := by
      rw [decoder, ← ContinuousLinearMap.comp_assoc, h, ContinuousLinearMap.zero_comp]
    change gram X - decoder X Y ∘L Y ∘L X† = gram X
    simp [hd]

end SixBirdsNeedles.XiCore
