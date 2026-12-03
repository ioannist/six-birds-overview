import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Constructed finite-dimensional Moore–Penrose inverse

No inverse, projection, or Penrose equation is supplied as a hypothesis.
The choice of a linear section is justified by surjectivity onto the range;
orthogonal projection removes its arbitrary kernel component.
-/

noncomputable section
open scoped InnerProductSpace InnerProduct
namespace SixBirdsNeedles.XiCore

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

local instance Pseudoinverse_complete_E : CompleteSpace E := FiniteDimensional.complete 𝕜 E
local instance Pseudoinverse_complete_F : CompleteSpace F := FiniteDimensional.complete 𝕜 F

private def rangeSection (L : E →L[𝕜] F) : L.range →L[𝕜] E :=
  (Classical.choose (L.toLinearMap.rangeRestrict.exists_rightInverse_of_surjective
    L.toLinearMap.range_rangeRestrict)).toContinuousLinearMap

omit [FiniteDimensional 𝕜 F] in
private theorem rangeSection_spec (L : E →L[𝕜] F) (z : L.range) :
    L (rangeSection L z) = z := by
  have h := LinearMap.congr_fun (Classical.choose_spec
    (L.toLinearMap.rangeRestrict.exists_rightInverse_of_surjective
      L.toLinearMap.range_rangeRestrict)) z
  exact congrArg Subtype.val h

/-- Moore–Penrose inverse, including singular and rectangular maps. -/
def pinv (L : E →L[𝕜] F) : F →L[𝕜] E :=
  L.kerᗮ.starProjection ∘L rangeSection L ∘L L.range.orthogonalProjection

omit [FiniteDimensional 𝕜 F] in
theorem apply_project_ker_orthogonal (L : E →L[𝕜] F) (x : E) :
    L (L.kerᗮ.starProjection x) = L x := by
  rw [Submodule.starProjection_orthogonal_val, map_sub]
  have h := L.ker.starProjection_apply_mem x
  change L (L.ker.starProjection x) = 0 at h
  rw [h, sub_zero]

omit [FiniteDimensional 𝕜 F] in
@[simp] theorem apply_pinv (L : E →L[𝕜] F) (z : F) :
    L (pinv L z) = L.range.starProjection z := by
  change L (L.kerᗮ.starProjection (rangeSection L (L.range.orthogonalProjection z))) = _
  rw [apply_project_ker_orthogonal, rangeSection_spec]
  rfl

omit [FiniteDimensional 𝕜 F] in
theorem pinv_mem_ker_orthogonal (L : E →L[𝕜] F) (z : F) :
    pinv L z ∈ L.kerᗮ := L.kerᗮ.starProjection_apply_mem _

omit [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F] in
/-- The minimal-norm lift is unique on the kernel complement. -/
theorem eq_of_apply_eq_of_mem_ker_orthogonal (L : E →L[𝕜] F)
    {x y : E} (hx : x ∈ L.kerᗮ) (hy : y ∈ L.kerᗮ) (h : L x = L y) : x = y := by
  have hk : x - y ∈ L.ker := by change L (x - y) = 0; simp [h]
  have ho : x - y ∈ L.kerᗮ := L.kerᗮ.sub_mem hx hy
  have hz : x - y ∈ (⊥ : Submodule 𝕜 E) := by
    rw [← L.ker.inf_orthogonal_eq_bot]
    exact ⟨hk, ho⟩
  exact sub_eq_zero.mp hz

omit [FiniteDimensional 𝕜 F] in
@[simp] theorem pinv_apply (L : E →L[𝕜] F) (x : E) :
    pinv L (L x) = L.kerᗮ.starProjection x := by
  apply eq_of_apply_eq_of_mem_ker_orthogonal L (pinv_mem_ker_orthogonal L _)
    (L.kerᗮ.starProjection_apply_mem _)
  rw [apply_pinv, apply_project_ker_orthogonal]
  exact Submodule.starProjection_eq_self_iff.mpr ⟨x, rfl⟩

omit [FiniteDimensional 𝕜 F] in
theorem comp_pinv (L : E →L[𝕜] F) :
    L ∘L pinv L = L.range.starProjection := ContinuousLinearMap.ext (apply_pinv L)

omit [FiniteDimensional 𝕜 F] in
theorem pinv_comp (L : E →L[𝕜] F) :
    pinv L ∘L L = L.kerᗮ.starProjection := ContinuousLinearMap.ext (pinv_apply L)

omit [FiniteDimensional 𝕜 F] in
/-- First Penrose equation. -/
theorem penrose_one (L : E →L[𝕜] F) : L ∘L pinv L ∘L L = L := by
  ext x
  exact (apply_pinv L (L x)).trans (Submodule.starProjection_eq_self_iff.mpr ⟨x, rfl⟩)

omit [FiniteDimensional 𝕜 F] in
/-- Second Penrose equation. -/
theorem penrose_two (L : E →L[𝕜] F) : pinv L ∘L L ∘L pinv L = pinv L := by
  ext z
  exact (pinv_apply L (pinv L z)).trans
    (Submodule.starProjection_eq_self_iff.mpr (pinv_mem_ker_orthogonal L z))

/-- Third Penrose equation. -/
theorem penrose_three (L : E →L[𝕜] F) : IsSelfAdjoint (L ∘L pinv L) := by
  rw [comp_pinv]
  exact isSelfAdjoint_starProjection _

omit [FiniteDimensional 𝕜 F] in
/-- Fourth Penrose equation. -/
theorem penrose_four (L : E →L[𝕜] F) : IsSelfAdjoint (pinv L ∘L L) := by
  rw [pinv_comp]
  exact isSelfAdjoint_starProjection _

omit [FiniteDimensional 𝕜 F] in
/-- Feasible minimum-norm lift, with an actual attained lower bound. -/
theorem pinv_minimum_norm (L : E →L[𝕜] F) {z : F} (hz : z ∈ L.range) :
    L (pinv L z) = z ∧ ∀ x, L x = z → ‖pinv L z‖ ≤ ‖x‖ := by
  refine ⟨(apply_pinv L z).trans (Submodule.starProjection_eq_self_iff.mpr hz), ?_⟩
  intro x hx
  rw [← hx, pinv_apply]
  exact L.kerᗮ.norm_starProjection_apply_le x

/-- The four Penrose equations determine the constructed inverse uniquely. -/
theorem pinv_unique (L : E →L[𝕜] F) (B : F →L[𝕜] E)
    (h1 : L ∘L B ∘L L = L) (h2 : B ∘L L ∘L B = B)
    (h3 : (L ∘L B)† = L ∘L B) (h4 : (B ∘L L)† = B ∘L L) : B = pinv L := by
  have hb (z : F) : B z ∈ L.kerᗮ := by
    apply (L.ker.mem_orthogonal _).mpr
    intro w hw
    change L w = 0 at hw
    have hz := congrArg (fun T : F →L[𝕜] E => T z) h2
    change B (L (B z)) = B z at hz
    rw [← hz]
    change inner 𝕜 w ((B ∘L L) (B z)) = 0
    rw [← h4, ContinuousLinearMap.adjoint_inner_right]
    simp [hw]
  have hlb (z : F) : L (B z) = L.range.starProjection z := by
    symm
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero (K := L.range) ⟨B z, rfl⟩
    rintro w ⟨x, rfl⟩
    change inner 𝕜 (z - (L ∘L B) z) (L x) = 0
    rw [inner_sub_left, ← ContinuousLinearMap.adjoint_inner_right, h3]
    have hx := congrArg (fun T : E →L[𝕜] F => T x) h1
    change (L ∘L B) (L x) = L x at hx
    rw [hx, sub_self]
  ext z
  apply eq_of_apply_eq_of_mem_ker_orthogonal L (hb z) (pinv_mem_ker_orthogonal L z)
  rw [hlb, apply_pinv]

@[simp] theorem pinv_adjoint (L : E →L[𝕜] F) : pinv (L†) = (pinv L)† := by
  symm
  apply pinv_unique
  · have h := congrArg ContinuousLinearMap.adjoint (penrose_one L)
    simpa [ContinuousLinearMap.comp_assoc] using h
  · have h := congrArg ContinuousLinearMap.adjoint (penrose_two L)
    simpa [ContinuousLinearMap.comp_assoc] using h
  · have h := penrose_four L
    change (pinv L ∘L L)† = pinv L ∘L L at h
    simpa [ContinuousLinearMap.adjoint_comp] using h.symm
  · have h := penrose_three L
    change (L ∘L pinv L)† = L ∘L pinv L at h
    simpa [ContinuousLinearMap.adjoint_comp] using h.symm

end SixBirdsNeedles.XiCore
