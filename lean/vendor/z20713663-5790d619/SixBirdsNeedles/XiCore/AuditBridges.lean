import SixBirdsNeedles.XiCore.AuditProcessing

noncomputable section
open scoped InnerProduct InnerProductSpace
namespace SixBirdsNeedles.XiCore
variable {𝕜 E E' F F' G G' : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup E'] [InnerProductSpace 𝕜 E'] [FiniteDimensional 𝕜 E']
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  [NormedAddCommGroup F'] [InnerProductSpace 𝕜 F'] [FiniteDimensional 𝕜 F']
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [FiniteDimensional 𝕜 G]
  [NormedAddCommGroup G'] [InnerProductSpace 𝕜 G'] [FiniteDimensional 𝕜 G']
local instance AuditBridges_complete_E : CompleteSpace E := FiniteDimensional.complete 𝕜 E
local instance AuditBridges_complete_EPrime : CompleteSpace E' := FiniteDimensional.complete 𝕜 E'
local instance AuditBridges_complete_F : CompleteSpace F := FiniteDimensional.complete 𝕜 F
local instance AuditBridges_complete_FPrime : CompleteSpace F' := FiniteDimensional.complete 𝕜 F'
local instance AuditBridges_complete_G : CompleteSpace G := FiniteDimensional.complete 𝕜 G
local instance AuditBridges_complete_GPrime : CompleteSpace G' := FiniteDimensional.complete 𝕜 G'

/-- Exact bridge for original PSD energies, under separate currency-preservation
conditions. No Schur-transport or pseudoinverse-comparison hypothesis is needed. -/
theorem audit_exact_bridge (C : E →L[𝕜] E) (hC : C.IsPositive)
    (C' : E' →L[𝕜] E') (hC' : C'.IsPositive)
    (D : E →L[𝕜] G) (L : E →L[𝕜] F) (D' : E' →L[𝕜] G') (L' : E' →L[𝕜] F')
    (A : F →L[𝕜] F') (B : G →L[𝕜] G') (hlegal : NullLegal C L) (hA : Faithful A L)
    (hD : auditCurrency C' D' = B ∘L auditCurrency C D ∘L B†)
    (hL : auditCurrency C' L' = A ∘L auditCurrency C L ∘L A†)
    (hDL : auditCross C' D' L' = B ∘L auditCross C D L ∘L A†) :
    auditResidual C' D' L' = B ∘L auditResidual C D L ∘L B† := by
  let Q := energyFactor C hC
  let Q' := energyFactor C' hC'
  have hfaith : Faithful A (Q.scaled L) := by
    intro y hy
    rw [Q.scaled_range L hlegal] at hy
    exact hA y hy
  have h := exact_reducing_bridge (Q.scaled D) (Q.scaled L) (Q'.scaled D') (Q'.scaled L') A B hfaith
  have hx : B ∘L Q.scaled D ∘L (Q.scaled L)† ∘L A† = B ∘L auditCross C D L ∘L A† := by
    rw [← ContinuousLinearMap.comp_assoc (Q.scaled D), Q.scaled_cross]
  rw [hx] at h
  simp only [Q.scaled_currency, Q'.scaled_currency, Q'.scaled_cross,
    Q.scaled_residual, Q'.scaled_residual] at h
  exact h hD hL hDL

/-- Correct original-energy Young bound, derived from actual probe addition. -/
theorem audit_add_young (C : E →L[𝕜] E) (hC : C.IsPositive)
    (D R : E →L[𝕜] G) (L : E →L[𝕜] F) {t : ℝ} (ht : 0 < t) :
    Loewner (auditResidual C (D + R) L)
      (((1 + t : ℝ) : 𝕜) • auditResidual C D L +
        ((1 + t⁻¹ : ℝ) : 𝕜) • auditResidual C R L) := by
  let Q := energyFactor C hC
  have h := residual_add_young (Q.scaled D) (Q.scaled R) (Q.scaled L) ht
  have hs : Q.scaled D + Q.scaled R = Q.scaled (D + R) :=
    (ContinuousLinearMap.add_comp _ _ _).symm
  rw [hs, Q.scaled_residual, Q.scaled_residual, Q.scaled_residual] at h
  exact h

/-- Full repaired defective bridge; the false additive residual identity is absent. -/
theorem audit_defective_bridge (C : E →L[𝕜] E) (hC : C.IsPositive)
    (C' : E' →L[𝕜] E') (hC' : C'.IsPositive)
    (D : E →L[𝕜] G) (L : E →L[𝕜] F) (D' R : E' →L[𝕜] G') (L' : E' →L[𝕜] F')
    (A : F →L[𝕜] F') (B : G →L[𝕜] G') (hlegal : NullLegal C L) (hA : Faithful A L)
    (hD : auditCurrency C' D' = B ∘L auditCurrency C D ∘L B†)
    (hL : auditCurrency C' L' = A ∘L auditCurrency C L ∘L A†)
    (hDL : auditCross C' D' L' = B ∘L auditCross C D L ∘L A†) {t : ℝ} (ht : 0 < t) :
    Loewner (auditResidual C' (D' + R) L')
      (((1 + t : ℝ) : 𝕜) • (B ∘L auditResidual C D L ∘L B†) +
        ((1 + t⁻¹ : ℝ) : 𝕜) • auditResidual C' R L') := by
  have h := audit_add_young C' hC' D' R L' ht
  rw [audit_exact_bridge C hC C' hC' D L D' L' A B hlegal hA hD hL hDL] at h
  exact h

end SixBirdsNeedles.XiCore
