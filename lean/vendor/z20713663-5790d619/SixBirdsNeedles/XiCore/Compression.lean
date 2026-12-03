import SixBirdsNeedles.XiCore.Capacity
import SixBirdsNeedles.XiCore.AuditProcessing
import SixBirdsNeedles.XiCore.AuditBridges

/-! A stronger repair: carrier restriction gives a one-sided bridge without
currency-preservation assumptions. This suffices for defective-bridge bounds.
-/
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
local instance Compression_complete_E : CompleteSpace E := FiniteDimensional.complete 𝕜 E
local instance Compression_complete_EPrime : CompleteSpace E' := FiniteDimensional.complete 𝕜 E'
local instance Compression_complete_F : CompleteSpace F := FiniteDimensional.complete 𝕜 F
local instance Compression_complete_FPrime : CompleteSpace F' := FiniteDimensional.complete 𝕜 F'
local instance Compression_complete_G : CompleteSpace G := FiniteDimensional.complete 𝕜 G
local instance Compression_complete_GPrime : CompleteSpace G' := FiniteDimensional.complete 𝕜 G'

theorem audit_cost_pullback (C : E →L[𝕜] E) (U : E' →L[𝕜] E) (x : E') :
    auditCost (U† ∘L C ∘L U) x = auditCost C (U x) := by
  simp only [auditCost, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]

omit [FiniteDimensional 𝕜 F] in
/-- Null legality survives an energy pullback; no invertibility of U is assumed. -/
theorem nullLegal_pullback (C : E →L[𝕜] E) (hC : C.IsPositive)
    (C' : E' →L[𝕜] E') (hC' : C'.IsPositive) (U : E' →L[𝕜] E)
    (henergy : C' = U† ∘L C ∘L U) (P : E →L[𝕜] F) (hP : NullLegal C P) :
    NullLegal C' (P ∘L U) := by
  intro x hx
  have hz := (auditCost_zero_iff C' hC' x).mpr hx
  rw [henergy, audit_cost_pullback] at hz
  exact hP ((auditCost_zero_iff C hC (U x)).mp hz)

/-- Restricting the carrier cannot increase a null-legal scalar probe's variational capacity. -/
theorem audit_currency_pullback_le (C : E →L[𝕜] E) (hC : C.IsPositive)
    (C' : E' →L[𝕜] E') (hC' : C'.IsPositive) (U : E' →L[𝕜] E)
    (henergy : C' = U† ∘L C ∘L U) (P : E →L[𝕜] F) (hP : NullLegal C P) :
    Loewner (auditCurrency C' (P ∘L U)) (auditCurrency C P) := by
  intro y
  obtain ⟨x, hx, heq, _⟩ := capacity_attained C' hC' (P ∘L U)
    (nullLegal_pullback C hC C' hC' U henergy P hP) y
  obtain ⟨_, _, _, hbound⟩ := capacity_attained C hC P hP y
  rw [henergy, audit_cost_pullback] at hx
  rw [← heq]
  exact hbound (U x) hx

/-- The correct one-sided replacement for isometry-only exact transport. -/
theorem audit_residual_pullback_le (C : E →L[𝕜] E) (hC : C.IsPositive)
    (C' : E' →L[𝕜] E') (hC' : C'.IsPositive) (U : E' →L[𝕜] E)
    (henergy : C' = U† ∘L C ∘L U) (D : E →L[𝕜] G) (L : E →L[𝕜] F)
    (hD : NullLegal C D) (hL : NullLegal C L) :
    Loewner (auditResidual C' (D ∘L U) (L ∘L U)) (auditResidual C D L) := by
  let A := auditDecoder C D L
  have hP : NullLegal C (D - A ∘L L) := by
    intro x hx
    change D x - A (L x) = 0
    have hd : D x = 0 := hD hx
    have hl : L x = 0 := hL hx
    simp [hd, hl]
  have h1 := audit_optimality C' hC' (D ∘L U) (L ∘L U) A
  have heq : D ∘L U - A ∘L (L ∘L U) = (D - A ∘L L) ∘L U := by
    simp only [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_assoc]
  rw [heq] at h1
  have h2 := audit_currency_pullback_le C hC C' hC' U henergy (D - A ∘L L) hP
  have h3 := audit_optimal_residual C hC D L A
  simp only [A, sub_self, ContinuousLinearMap.zero_comp, add_zero] at h3
  rw [h3] at h2
  exact fun z => (h1 z).trans (h2 z)

/-- Native faithful coordinates and target post-processing preserve the one-sided bridge. -/
theorem audit_compression_bridge (C : E →L[𝕜] E) (hC : C.IsPositive)
    (C' : E' →L[𝕜] E') (hC' : C'.IsPositive) (U : E' →L[𝕜] E)
    (henergy : C' = U† ∘L C ∘L U) (D : E →L[𝕜] G) (L : E →L[𝕜] F)
    (hD : NullLegal C D) (hL : NullLegal C L)
    (A : F →L[𝕜] F') (B : G →L[𝕜] G') (hA : Faithful A L) :
    Loewner (auditResidual C' (B ∘L D ∘L U) (A ∘L L ∘L U))
      (B ∘L auditResidual C D L ∘L B†) := by
  have ha : Faithful A (L ∘L U) := by
    intro y hy
    obtain ⟨x, rfl⟩ := hy
    exact hA _ ⟨U x, rfl⟩
  rw [audit_post_processing C' hC', audit_faithful_equality C' hC' (D ∘L U) (L ∘L U) A
    (nullLegal_pullback C hC C' hC' U henergy L hL) ha]
  exact loewner_congr (audit_residual_pullback_le C hC C' hC' U henergy D L hD hL) B

/-- The defective bound survives even when carrier restriction loses currency.
Energy pullback, null legality, and native faithfulness suffice; exact transport is unnecessary. -/
theorem audit_defective_compression (C : E →L[𝕜] E) (hC : C.IsPositive)
    (C' : E' →L[𝕜] E') (hC' : C'.IsPositive) (U : E' →L[𝕜] E)
    (henergy : C' = U† ∘L C ∘L U) (D : E →L[𝕜] G) (L : E →L[𝕜] F)
    (hD : NullLegal C D) (hL : NullLegal C L)
    (A : F →L[𝕜] F') (B : G →L[𝕜] G') (hA : Faithful A L)
    (R : E' →L[𝕜] G') {t : ℝ} (ht : 0 < t) :
    Loewner (auditResidual C' (B ∘L D ∘L U + R) (A ∘L L ∘L U))
      (((1 + t : ℝ) : 𝕜) • (B ∘L auditResidual C D L ∘L B†) +
        ((1 + t⁻¹ : ℝ) : 𝕜) • auditResidual C' R (A ∘L L ∘L U)) := by
  have hc := audit_compression_bridge C hC C' hC' U henergy D L hD hL A B hA
  have hy := audit_add_young C' hC' (B ∘L D ∘L U) R (A ∘L L ∘L U) ht
  intro z
  apply (hy z).trans
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    inner_add_right, inner_smul_right, map_add, RCLike.mul_re,
    RCLike.ofReal_re, RCLike.ofReal_im, zero_add, zero_mul, sub_zero]
  exact add_le_add (mul_le_mul_of_nonneg_left (hc z) (by linarith : 0 ≤ 1 + t)) le_rfl

end SixBirdsNeedles.XiCore
