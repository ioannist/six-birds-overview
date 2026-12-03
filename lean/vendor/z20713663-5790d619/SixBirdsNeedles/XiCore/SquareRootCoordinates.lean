import SixBirdsNeedles.XiCore.PositiveRoot
import SixBirdsNeedles.XiCore.AuditProcessing

/-! Literal legal-support square-root coordinates and their exact original-energy return. -/
noncomputable section
open scoped InnerProduct InnerProductSpace
namespace SixBirdsNeedles.XiCore
variable {𝕜 E F G : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [FiniteDimensional 𝕜 G]
local instance SquareRootCoordinates_complete_E : CompleteSpace E := FiniteDimensional.complete 𝕜 E
local instance SquareRootCoordinates_complete_F : CompleteSpace F := FiniteDimensional.complete 𝕜 F
local instance SquareRootCoordinates_complete_G : CompleteSpace G := FiniteDimensional.complete 𝕜 G

/-- The paper's restricted audit operator C₀. -/
def legalEnergy (C : E →L[𝕜] E) : C.kerᗮ →L[𝕜] C.kerᗮ :=
  C.kerᗮ.orthogonalProjection ∘L C ∘L C.kerᗮ.subtypeL

theorem legalEnergy_positive (C : E →L[𝕜] E) (hC : C.IsPositive) :
    (legalEnergy C).IsPositive := by
  simpa only [legalEnergy, Submodule.adjoint_subtypeL] using hC.adjoint_conj C.kerᗮ.subtypeL

theorem root_mem_support (C : E →L[𝕜] E) (hC : C.IsPositive) (x : E) :
    positiveRoot C x ∈ C.kerᗮ := by
  rw [← positiveRoot_kernel C hC]
  have h := adjoint_mem_ker_orthogonal (positiveRoot C) x
  rwa [(positiveRoot_positive C).isSelfAdjoint.adjoint_eq] at h

theorem inverseRoot_mem_support (C : E →L[𝕜] E) (hC : C.IsPositive) (x : E) :
    pinv (positiveRoot C) x ∈ C.kerᗮ := by
  rw [← positiveRoot_kernel C hC]
  exact pinv_mem_ker_orthogonal _ _

/-- The root restricted to the legal energy space. -/
def rootOnSupport (C : E →L[𝕜] E) (hC : C.IsPositive) : C.kerᗮ →L[𝕜] C.kerᗮ :=
  (positiveRoot C ∘L C.kerᗮ.subtypeL).codRestrict C.kerᗮ
    (fun x => root_mem_support C hC x)

/-- The inverse root on the legal support; constructed even when C is singular on E. -/
def inverseRootOnSupport (C : E →L[𝕜] E) (hC : C.IsPositive) : C.kerᗮ →L[𝕜] C.kerᗮ :=
  (pinv (positiveRoot C) ∘L C.kerᗮ.subtypeL).codRestrict C.kerᗮ
    (fun x => inverseRoot_mem_support C hC x)

theorem rootOnSupport_positive (C : E →L[𝕜] E) (hC : C.IsPositive) :
    (rootOnSupport C hC).IsPositive := by
  have heq : rootOnSupport C hC = C.kerᗮ.orthogonalProjection ∘L positiveRoot C ∘L C.kerᗮ.subtypeL := by
    ext x
    exact (Submodule.starProjection_eq_self_iff.mpr (root_mem_support C hC x)).symm
  rw [heq]
  simpa only [Submodule.adjoint_subtypeL] using
    (positiveRoot_positive C).adjoint_conj C.kerᗮ.subtypeL

theorem rootOnSupport_square (C : E →L[𝕜] E) (hC : C.IsPositive) :
    rootOnSupport C hC ∘L rootOnSupport C hC = legalEnergy C := by
  ext x
  change positiveRoot C (positiveRoot C (x : E)) = C.kerᗮ.starProjection (C x)
  have hs := congrArg (fun T : E →L[𝕜] E => T x) (positiveRoot_square C hC)
  change positiveRoot C (positiveRoot C (x : E)) = C x at hs
  rw [hs]
  symm
  apply Submodule.starProjection_eq_self_iff.mpr
  have h := adjoint_mem_ker_orthogonal C x
  rwa [hC.isSelfAdjoint.adjoint_eq] at h

/-- Exact identification with the manuscript's unique positive C₀^{1/2}. -/
theorem rootOnSupport_eq_positiveRoot (C : E →L[𝕜] E) (hC : C.IsPositive) :
    rootOnSupport C hC = positiveRoot (legalEnergy C) :=
  (positiveRoot_unique _ _ (rootOnSupport_positive C hC) (rootOnSupport_square C hC)).symm

/-- C₀^{-1/2} is a true two-sided inverse on the legal support. -/
theorem legal_inverseRoot (C : E →L[𝕜] E) (hC : C.IsPositive) :
    inverseRootOnSupport C hC ∘L rootOnSupport C hC = ContinuousLinearMap.id 𝕜 C.kerᗮ ∧
    rootOnSupport C hC ∘L inverseRootOnSupport C hC = ContinuousLinearMap.id 𝕜 C.kerᗮ := by
  constructor <;> ext x
  · exact (audit_inverse_on_support (positiveRoot C) (positiveRoot_positive C)
      (by simpa only [positiveRoot_kernel C hC] using x.property)).1
  · exact (audit_inverse_on_support (positiveRoot C) (positiveRoot_positive C)
      (by simpa only [positiveRoot_kernel C hC] using x.property)).2

/-- Literal T_F = F₀ C₀^{-1/2}, with domain exactly the legal energy space. -/
def squareRootScaled (C : E →L[𝕜] E) (hC : C.IsPositive) (P : E →L[𝕜] F) : C.kerᗮ →L[𝕜] F :=
  P ∘L C.kerᗮ.subtypeL ∘L inverseRootOnSupport C hC

/-- The legal-space inverse root has original-energy inverse Gram C†. -/
theorem legal_inverseRoot_gram (C : E →L[𝕜] E) (hC : C.IsPositive) :
    gram (C.kerᗮ.subtypeL ∘L inverseRootOnSupport C hC) = pinv C := by
  have hi : C.kerᗮ.subtypeL ∘L inverseRootOnSupport C hC =
      pinv (positiveRoot C) ∘L C.kerᗮ.subtypeL := by ext x; rfl
  have hs : (pinv (positiveRoot C))† = pinv (positiveRoot C) := by
    rw [← pinv_adjoint, (positiveRoot_positive C).isSelfAdjoint.adjoint_eq]
  have hp : C.kerᗮ.starProjection ∘L pinv (positiveRoot C) = pinv (positiveRoot C) := by
    ext x
    exact Submodule.starProjection_eq_self_iff.mpr (inverseRoot_mem_support C hC x)
  rw [hi]
  simp only [gram, ContinuousLinearMap.adjoint_comp, Submodule.adjoint_subtypeL,
    hs, ContinuousLinearMap.comp_assoc]
  change pinv (positiveRoot C) ∘L C.kerᗮ.starProjection ∘L pinv (positiveRoot C) = pinv C
  rw [hp]
  simpa only [gram, hs] using inverseRoot_gram C hC

/-- Exact currency equality, closing the coordinate-convention coverage gap. -/
theorem squareRootScaled_currency (C : E →L[𝕜] E) (hC : C.IsPositive) (P : E →L[𝕜] F) :
    gram (squareRootScaled C hC P) = auditCurrency C P := by
  rw [squareRootScaled, gram_comp, legal_inverseRoot_gram]
  rfl

/-- The literal inverse root equals the constructed pseudoinverse of C₀^{1/2}. -/
theorem inverseRootOnSupport_eq_pinv (C : E →L[𝕜] E) (hC : C.IsPositive) :
    inverseRootOnSupport C hC = pinv (positiveRoot (legalEnergy C)) := by
  rw [← rootOnSupport_eq_positiveRoot C hC]
  obtain ⟨hl, hr⟩ := legal_inverseRoot C hC
  apply pinv_unique
  · rw [← ContinuousLinearMap.comp_assoc, hr, ContinuousLinearMap.id_comp]
  · rw [← ContinuousLinearMap.comp_assoc, hl, ContinuousLinearMap.id_comp]
  · rw [hr]; simp
  · rw [hl]; simp

omit [FiniteDimensional 𝕜 G] in
/-- The rectangular currencies agree, so all decoder and residual identities transfer. -/
theorem squareRootScaled_cross (C : E →L[𝕜] E) (hC : C.IsPositive)
    (D : E →L[𝕜] G) (L : E →L[𝕜] F) :
    squareRootScaled C hC D ∘L (squareRootScaled C hC L)† = auditCross C D L := by
  let Q := C.kerᗮ.subtypeL ∘L inverseRootOnSupport C hC
  change (D ∘L Q) ∘L (L ∘L Q)† = _
  simp only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_assoc]
  rw [← ContinuousLinearMap.comp_assoc Q (Q†), ← gram]
  rw [show gram Q = pinv C from legal_inverseRoot_gram C hC]
  rfl

/-- The Schur residual in the paper's literal square-root coordinates is the original Xi. -/
theorem squareRootScaled_residual (C : E →L[𝕜] E) (hC : C.IsPositive)
    (D : E →L[𝕜] G) (L : E →L[𝕜] F) :
    xi (squareRootScaled C hC D) (squareRootScaled C hC L) = auditResidual C D L := by
  simp only [xi_schur, squareRootScaled_currency, squareRootScaled_cross,
    auditResidual, auditDecoder, ContinuousLinearMap.comp_assoc]

omit [FiniteDimensional 𝕜 F] in
/-- Legal square-root coordinates return the actual original probe value. -/
theorem squareRootScaled_return (C : E →L[𝕜] E) (hC : C.IsPositive)
    (P : E →L[𝕜] F) (hP : NullLegal C P) (x : E) :
    squareRootScaled C hC P (rootOnSupport C hC (C.kerᗮ.orthogonalProjection x)) = P x := by
  have hi := congrArg (fun T : C.kerᗮ →L[𝕜] C.kerᗮ => T (C.kerᗮ.orthogonalProjection x))
    (legal_inverseRoot C hC).1
  change P (C.kerᗮ.subtypeL ((inverseRootOnSupport C hC ∘L rootOnSupport C hC)
    (C.kerᗮ.orthogonalProjection x))) = P x
  dsimp only at hi
  rw [hi]
  change P (C.kerᗮ.starProjection x) = P x
  rw [Submodule.starProjection_orthogonal_val, map_sub]
  have hz : P (C.ker.starProjection x) = 0 := hP (C.ker.starProjection_apply_mem x)
  rw [hz, sub_zero]

/-- Original audit energy is the squared norm of the positive-root analysis. -/
theorem cost_eq_root_norm (C : E →L[𝕜] E) (hC : C.IsPositive) (x : E) :
    auditCost C x = ‖positiveRoot C x‖ ^ 2 := by
  have h := gram_quadratic (positiveRoot C) x
  rw [positiveRoot_gram C hC, (positiveRoot_positive C).isSelfAdjoint.adjoint_eq] at h
  exact h

/-- The restricted form has exactly the original energy on legal vectors. -/
theorem legalEnergy_cost (C : E →L[𝕜] E) (x : C.kerᗮ) :
    auditCost (legalEnergy C) x = auditCost C (x : E) := by
  change RCLike.re ⟪x, C.kerᗮ.orthogonalProjection (C (x : E))⟫_𝕜 = _
  rw [← C.kerᗮ.adjoint_subtypeL, ContinuousLinearMap.adjoint_inner_right]
  rfl

/-- Strict positivity on the legal space includes singular original energies. -/
theorem legalEnergy_strictly_positive (C : E →L[𝕜] E) (hC : C.IsPositive)
    (x : C.kerᗮ) (hx : x ≠ 0) : 0 < auditCost (legalEnergy C) x := by
  rw [legalEnergy_cost]
  apply auditCost_positive_on_support C hC x.property
  intro hz
  exact hx (Subtype.ext hz)

namespace EnergyFactor
variable {C : E →L[𝕜] E} (Q : EnergyFactor C)

/-- A concrete isometric embedding of the minimal square-root coordinates into any energy frame. -/
def rootToFactor (hC : C.IsPositive) : C.kerᗮ →ₗᵢ[𝕜] EuclideanSpace 𝕜 (Fin Q.dimension) where
  toLinearMap := (Q.synthesis† ∘L C.kerᗮ.subtypeL ∘L inverseRootOnSupport C hC).toLinearMap
  norm_map' x := by
    have h := (Q.cost_eq_norm (pinv (positiveRoot C) x)).symm.trans
      (cost_eq_root_norm C hC (pinv (positiveRoot C) x))
    have hx : (x : E) ∈ (positiveRoot C).kerᗮ := by
      simpa only [positiveRoot_kernel C hC] using x.property
    rw [(audit_inverse_on_support (positiveRoot C) (positiveRoot_positive C) hx).2] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

omit [FiniteDimensional 𝕜 F] in
/-- Explicit coordinate translation, with exact probe readouts and no chosen bridge hypothesis. -/
theorem scaled_rootToFactor (hC : C.IsPositive) (P : E →L[𝕜] F) (hP : NullLegal C P) :
    Q.scaled P ∘L (Q.rootToFactor hC).toContinuousLinearMap = squareRootScaled C hC P := by
  ext x
  exact Q.scaled_analysis P hP (pinv (positiveRoot C) x)

end EnergyFactor

end SixBirdsNeedles.XiCore
