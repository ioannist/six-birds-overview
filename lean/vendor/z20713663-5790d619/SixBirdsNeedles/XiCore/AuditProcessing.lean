import SixBirdsNeedles.XiCore.AuditResidual

noncomputable section
open scoped InnerProduct InnerProductSpace
namespace SixBirdsNeedles.XiCore
variable {𝕜 E F G H : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [FiniteDimensional 𝕜 G]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [FiniteDimensional 𝕜 H]
local instance AuditProcessing_complete_E : CompleteSpace E := FiniteDimensional.complete 𝕜 E
local instance AuditProcessing_complete_F : CompleteSpace F := FiniteDimensional.complete 𝕜 F
local instance AuditProcessing_complete_G : CompleteSpace G := FiniteDimensional.complete 𝕜 G
local instance AuditProcessing_complete_H : CompleteSpace H := FiniteDimensional.complete 𝕜 H

 theorem audit_post_processing (C : E →L[𝕜] E) (hC : C.IsPositive)
    (D : E →L[𝕜] G) (L : E →L[𝕜] F) (A : G →L[𝕜] H) :
    auditResidual C (A ∘L D) L = A ∘L auditResidual C D L ∘L A† := by
  let Q := energyFactor C hC
  rw [← Q.scaled_residual, Q.scaled_comp, dissolving_post_processing, Q.scaled_residual]

theorem audit_coarsening (C : E →L[𝕜] E) (hC : C.IsPositive)
    (D : E →L[𝕜] G) (L : E →L[𝕜] F) (A : F →L[𝕜] H) :
    Loewner (auditResidual C D L) (auditResidual C D (A ∘L L)) := by
  let Q := energyFactor C hC
  rw [← Q.scaled_residual, ← Q.scaled_residual, Q.scaled_comp]
  exact native_coarsening _ _ _

theorem audit_faithful_equality (C : E →L[𝕜] E) (hC : C.IsPositive)
    (D : E →L[𝕜] G) (L : E →L[𝕜] F) (A : F →L[𝕜] H)
    (hL : NullLegal C L) (hA : Faithful A L) :
    auditResidual C D (A ∘L L) = auditResidual C D L := by
  let Q := energyFactor C hC
  rw [← Q.scaled_residual, ← Q.scaled_residual, Q.scaled_comp]
  apply faithful_native_equality
  intro y hy
  rw [Q.scaled_range L hL] at hy
  exact hA y hy

namespace EnergyFactor
variable {C : E →L[𝕜] E} (Q : EnergyFactor C)
omit [FiniteDimensional 𝕜 F] [FiniteDimensional 𝕜 H] in
theorem scaled_joint (L : E →L[𝕜] F) (M : E →L[𝕜] H) :
    Q.scaled (joint L M) = joint (Q.scaled L) (Q.scaled M) := by
  ext x
  rfl

omit [FiniteDimensional 𝕜 G] in
theorem scaled_conditional (D : E →L[𝕜] G) (M : E →L[𝕜] H) (L : E →L[𝕜] F) :
    conditionalCross (Q.scaled D) (Q.scaled M) (Q.scaled L) =
      auditCross C D M - auditDecoder C D L ∘L (auditCross C M L)† := by
  rw [conditionalCross, Q.scaled_cross, Q.scaled_decoder]
  have h : Q.scaled L ∘L (Q.scaled M)† = (auditCross C M L)† := by
    rw [← Q.scaled_cross M L, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint]
  rw [h]
end EnergyFactor

def auditConditionalCross (C : E →L[𝕜] E) (D : E →L[𝕜] G)
    (M : E →L[𝕜] H) (L : E →L[𝕜] F) : H →L[𝕜] G :=
  auditCross C D M - auditDecoder C D L ∘L (auditCross C M L)†

theorem audit_chain_rule (C : E →L[𝕜] E) (hC : C.IsPositive)
    (D : E →L[𝕜] G) (L : E →L[𝕜] F) (M : E →L[𝕜] H) :
    auditResidual C D (joint L M) = auditResidual C D L -
      auditConditionalCross C D M L ∘L pinv (auditResidual C M L) ∘L
        (auditConditionalCross C D M L)† := by
  let Q := energyFactor C hC
  rw [← Q.scaled_residual, Q.scaled_joint, chain_rule,
    Q.scaled_residual, Q.scaled_residual, Q.scaled_conditional]
  rfl

theorem audit_extension_monotone (C : E →L[𝕜] E) (hC : C.IsPositive)
    (D : E →L[𝕜] G) (L : E →L[𝕜] F) (M : E →L[𝕜] H) :
    Loewner (auditResidual C D (joint L M)) (auditResidual C D L) := by
  let Q := energyFactor C hC
  rw [← Q.scaled_residual, ← Q.scaled_residual, Q.scaled_joint]
  exact extension_monotone _ _ _

theorem audit_saturation (C : E →L[𝕜] E) (hC : C.IsPositive)
    (D : E →L[𝕜] G) (L : E →L[𝕜] F) (B : F →L[𝕜] H) :
    auditResidual C D (joint L (B ∘L L)) = auditResidual C D L := by
  let Q := energyFactor C hC
  rw [← Q.scaled_residual, ← Q.scaled_residual, Q.scaled_joint, Q.scaled_comp]
  exact same_family_saturation _ _ _

theorem audit_blind_spot_witness (C : E →L[𝕜] E) (hC : C.IsPositive)
    (D : E →L[𝕜] G) (L : E →L[𝕜] F) (Omega : G →L[𝕜] G) :
    ¬ Loewner (auditResidual C D L) Omega ↔
      ∃ z, 0 < RCLike.re ⟪z, (auditResidual C D L - Omega) z⟫_𝕜 := by
  rw [← (energyFactor C hC).scaled_residual]
  exact blind_spot_witness _ _ _

theorem audit_blind_spot_maximum [Nontrivial G] (C : E →L[𝕜] E) (hC : C.IsPositive)
    (D : E →L[𝕜] G) (L : E →L[𝕜] F) (Omega : G →L[𝕜] G) (hOmega : IsSelfAdjoint Omega) :
    ∃ (lambda : ℝ) (z : G), ‖z‖ = 1 ∧ (auditResidual C D L - Omega) z = (lambda : 𝕜) • z ∧
      RCLike.re ⟪z, (auditResidual C D L - Omega) z⟫_𝕜 = lambda ∧
      ∀ y : G, ‖y‖ = 1 → RCLike.re ⟪y, (auditResidual C D L - Omega) y⟫_𝕜 ≤ lambda := by
  rw [← (energyFactor C hC).scaled_residual]
  exact blind_spot_maximum _ _ _ hOmega

end SixBirdsNeedles.XiCore
