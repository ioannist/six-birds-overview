import SixBirdsNeedles.MainCore.Packaged

/-! Exact directional content of strict-extension repair in constructed energy coordinates. -/
noncomputable section
open scoped InnerProduct InnerProductSpace
namespace SixBirdsNeedles.MainCore
open XiCore
variable {𝕜 E F G H : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [FiniteDimensional 𝕜 G]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [FiniteDimensional 𝕜 H]
local instance CriticalPair_complete_E : CompleteSpace E := FiniteDimensional.complete 𝕜 E
local instance CriticalPair_complete_F : CompleteSpace F := FiniteDimensional.complete 𝕜 F
local instance CriticalPair_complete_G : CompleteSpace G := FiniteDimensional.complete 𝕜 G
local instance CriticalPair_complete_H : CompleteSpace H := FiniteDimensional.complete 𝕜 H

/-- The target component captured by genuinely new native information. -/
def capturedTarget (D : E →L[𝕜] G) (L : E →L[𝕜] F) (M : E →L[𝕜] H) : E →L[𝕜] G :=
  residualMap D L ∘L (residualMap M L).kerᗮ.starProjection

/-- Exact loss, derived from orthogonal conditioning rather than an assumed Schur update. -/
theorem extension_exact_loss (D : E →L[𝕜] G) (L : E →L[𝕜] F) (M : E →L[𝕜] H) :
    xi D L - xi D (joint L M) = gram (capturedTarget D L M) := by
  rw [iterated_residual, projection_identity D L, projection_identity]
  change gram (residualMap D L) -
      gram (residualMap D L ∘L (residualMap M L).ker.starProjection) = _
  apply sub_eq_iff_eq_add.mpr
  simpa only [capturedTarget, add_comm] using
    gram_projection_split (residualMap D L) (residualMap M L).ker

/-- The energy lost in a specified target direction is precisely its captured squared norm. -/
theorem extension_direction_loss (D : E →L[𝕜] G) (L : E →L[𝕜] F)
    (M : E →L[𝕜] H) (z : G) :
    RCLike.re ⟪z, (xi D L - xi D (joint L M)) z⟫_𝕜 =
      ‖(residualMap M L).kerᗮ.starProjection (((residualMap D L)†) z)‖ ^ 2 := by
  rw [extension_exact_loss, gram_quadratic]
  simp only [capturedTarget, ContinuousLinearMap.adjoint_comp, adjoint_projection,
    ContinuousLinearMap.comp_apply]

/-- Strict contraction concerns target-coupled directions, not merely native novelty. -/
theorem strict_direction_iff (D : E →L[𝕜] G) (L : E →L[𝕜] F)
    (M : E →L[𝕜] H) (z : G) :
    RCLike.re ⟪z, xi D (joint L M) z⟫_𝕜 < RCLike.re ⟪z, xi D L z⟫_𝕜 ↔
      (residualMap M L).kerᗮ.starProjection (((residualMap D L)†) z) ≠ 0 := by
  have h := extension_direction_loss D L M z
  simp only [ContinuousLinearMap.sub_apply, inner_sub_right, map_sub] at h
  rw [← sub_pos, h]
  simp [sq_pos_iff]

/-- Quantifies exactly how much capture is needed to repair this original witness budget. -/
theorem repairs_direction_iff (D : E →L[𝕜] G) (L : E →L[𝕜] F)
    (M : E →L[𝕜] H) (Omega : G →L[𝕜] G) (z : G) :
    RCLike.re ⟪z, xi D (joint L M) z⟫_𝕜 ≤ RCLike.re ⟪z, Omega z⟫_𝕜 ↔
      RCLike.re ⟪z, (xi D L - Omega) z⟫_𝕜 ≤
        ‖(residualMap M L).kerᗮ.starProjection (((residualMap D L)†) z)‖ ^ 2 := by
  have h := extension_direction_loss D L M z
  simp only [ContinuousLinearMap.sub_apply, inner_sub_right, map_sub] at h ⊢
  constructor <;> intro hh <;> linarith

/-- Original-energy directional loss uses the actual constructed normalization of the audit. -/
theorem audit_extension_direction_loss (C : E →L[𝕜] E) (hC : C.IsPositive)
    (D : E →L[𝕜] G) (L : E →L[𝕜] F) (M : E →L[𝕜] H) (z : G) :
    let Q := energyFactor C hC
    RCLike.re ⟪z, (auditResidual C D L - auditResidual C D (joint L M)) z⟫_𝕜 =
      ‖(residualMap (Q.scaled M) (Q.scaled L)).kerᗮ.starProjection
        (((residualMap (Q.scaled D) (Q.scaled L))†) z)‖ ^ 2 := by
  let Q := energyFactor C hC
  rw [← Q.scaled_residual, ← Q.scaled_residual, Q.scaled_joint]
  exact extension_direction_loss _ _ _ z

/-- All clauses of the strict-extension interface, including the exact directional strictness test. -/
theorem strict_extension_contraction (C : E →L[𝕜] E) (hC : C.IsPositive)
    (D : E →L[𝕜] G) (L : E →L[𝕜] F) (M : E →L[𝕜] H) :
    (auditResidual C D (joint L M) = auditResidual C D L -
      auditConditionalCross C D M L ∘L pinv (auditResidual C M L) ∘L
        (auditConditionalCross C D M L)†) ∧
    Loewner (auditResidual C D (joint L M)) (auditResidual C D L) ∧
    (∀ z, let Q := energyFactor C hC
      RCLike.re ⟪z, auditResidual C D (joint L M) z⟫_𝕜 <
          RCLike.re ⟪z, auditResidual C D L z⟫_𝕜 ↔
        (residualMap (Q.scaled M) (Q.scaled L)).kerᗮ.starProjection
          (((residualMap (Q.scaled D) (Q.scaled L))†) z) ≠ 0) := by
  refine ⟨audit_chain_rule C hC D L M, audit_extension_monotone C hC D L M, ?_⟩
  intro z
  let Q := energyFactor C hC
  rw [← Q.scaled_residual, ← Q.scaled_residual, Q.scaled_joint]
  exact strict_direction_iff _ _ _ z

end SixBirdsNeedles.MainCore
