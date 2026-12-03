import SixBirdsNeedles.XiCore.AuditProcessing

noncomputable section
open scoped InnerProduct InnerProductSpace
namespace SixBirdsNeedles.XiCore
variable {𝕜 E F G : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [FiniteDimensional 𝕜 G]
local instance Positivity_complete_E : CompleteSpace E := FiniteDimensional.complete 𝕜 E
local instance Positivity_complete_F : CompleteSpace F := FiniteDimensional.complete 𝕜 F
local instance Positivity_complete_G : CompleteSpace G := FiniteDimensional.complete 𝕜 G

/-- The quadratic order is exactly the usual PSD-difference order on Hermitian operators. -/
theorem loewner_iff_positive_sub (S T : G →L[𝕜] G)
    (hS : IsSelfAdjoint S) (hT : IsSelfAdjoint T) :
    Loewner S T ↔ (T - S).IsPositive := by
  rw [ContinuousLinearMap.isPositive_def']
  simp only [(hT.sub hS), true_and, ContinuousLinearMap.reApplyInnerSelf_apply,
    inner_re_symm, ContinuousLinearMap.sub_apply, inner_sub_right, map_sub, sub_nonneg]
  rfl

theorem gram_positive (T : E →L[𝕜] G) : (gram T).IsPositive :=
  ContinuousLinearMap.isPositive_self_comp_adjoint T

theorem xi_positive (D : E →L[𝕜] G) (L : E →L[𝕜] F) : (xi D L).IsPositive := by
  rw [projection_identity]
  exact gram_positive _

theorem audit_currency_positive (C : E →L[𝕜] E) (hC : C.IsPositive) (P : E →L[𝕜] F) :
    (auditCurrency C P).IsPositive := by
  rw [auditCurrency, ← (energyFactor C hC).scaled_currency]
  exact gram_positive _

theorem audit_residual_positive (C : E →L[𝕜] E) (hC : C.IsPositive)
    (D : E →L[𝕜] G) (L : E →L[𝕜] F) : (auditResidual C D L).IsPositive := by
  rw [← (energyFactor C hC).scaled_residual]
  exact xi_positive _ _

end SixBirdsNeedles.XiCore
