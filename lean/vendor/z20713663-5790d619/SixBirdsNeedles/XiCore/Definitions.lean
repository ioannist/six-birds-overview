import SixBirdsNeedles.XiCore.AuditResidual

/-! Named counterparts for the additional definitions in the full Xi manuscript. -/
noncomputable section
open scoped InnerProduct
namespace SixBirdsNeedles.XiCore
variable {𝕜 E F G : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [FiniteDimensional 𝕜 G]
local instance Definitions_complete_E : CompleteSpace E := FiniteDimensional.complete 𝕜 E
local instance Definitions_complete_F : CompleteSpace F := FiniteDimensional.complete 𝕜 F
local instance Definitions_complete_G : CompleteSpace G := FiniteDimensional.complete 𝕜 G

/-- Primitive audit data. Positivity is the paper's standing hypothesis. -/
structure AuditEnergy (𝕜 E : Type*) [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] where
  operator : E →L[𝕜] E
  positive : operator.IsPositive

/-- The paper's concrete realization of the legal energy quotient. -/
def legalSupport (C : E →L[𝕜] E) : Submodule 𝕜 E := C.kerᗮ

/-- The constructed projection onto the represented native directions. -/
def nativeExplanationProjection (L : E →L[𝕜] F) : E →L[𝕜] E := L.kerᗮ.starProjection

/-- Signed discrepancy against a declared residual budget. -/
def auditDefect (C : E →L[𝕜] E) (D : E →L[𝕜] G) (L : E →L[𝕜] F)
    (Omega : G →L[𝕜] G) : G →L[𝕜] G := auditResidual C D L - Omega

/-- The restriction F_0 used in the manuscript's legal-quotient formulas. -/
def legalProbe (C : E →L[𝕜] E) (P : E →L[𝕜] F) : C.kerᗮ →L[𝕜] F :=
  P ∘L C.kerᗮ.subtypeL

omit [FiniteDimensional 𝕜 F] in
theorem legalProbe_range (C : E →L[𝕜] E) (P : E →L[𝕜] F) (hP : NullLegal C P) :
    (legalProbe C P).range = P.range := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x, rfl⟩
  · rintro ⟨x, rfl⟩
    refine ⟨C.kerᗮ.orthogonalProjection x, ?_⟩
    change P (C.kerᗮ.starProjection x) = P x
    rw [Submodule.starProjection_orthogonal_val, map_sub]
    have hz : P (C.ker.starProjection x) = 0 := hP (C.ker.starProjection_apply_mem x)
    rw [hz, sub_zero]

/-- The displayed projection formula, for arbitrary energy-normalized probes. -/
theorem projection_native (D : E →L[𝕜] G) (L : E →L[𝕜] F) :
    xi D L = D ∘L (ContinuousLinearMap.id 𝕜 E - nativeExplanationProjection L) ∘L D† := by
  rw [xi, ← ContinuousLinearMap.comp_assoc (decoder D L), decoder_comp]
  simp only [gram, nativeExplanationProjection, ContinuousLinearMap.comp_sub,
    ContinuousLinearMap.sub_comp, ContinuousLinearMap.id_comp,
    ContinuousLinearMap.comp_assoc]

/-- The native explanation operator is the actual orthogonal range projection. -/
theorem native_projection_properties (L : E →L[𝕜] F) :
    IsIdempotentElem (nativeExplanationProjection L) ∧
    IsSelfAdjoint (nativeExplanationProjection L) ∧
    (nativeExplanationProjection L).range = L†.range := by
  refine ⟨L.kerᗮ.isIdempotentElem_starProjection, isSelfAdjoint_starProjection _, ?_⟩
  rw [nativeExplanationProjection, Submodule.range_starProjection,
    ContinuousLinearMap.orthogonal_ker, Submodule.topologicalClosure_eq_self]

end SixBirdsNeedles.XiCore
