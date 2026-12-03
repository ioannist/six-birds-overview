import SixBirdsNeedles.XiCore.DataProcessing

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
local instance Bridges_complete_E : CompleteSpace E := FiniteDimensional.complete 𝕜 E
local instance Bridges_complete_EPrime : CompleteSpace E' := FiniteDimensional.complete 𝕜 E'
local instance Bridges_complete_F : CompleteSpace F := FiniteDimensional.complete 𝕜 F
local instance Bridges_complete_FPrime : CompleteSpace F' := FiniteDimensional.complete 𝕜 F'
local instance Bridges_complete_G : CompleteSpace G := FiniteDimensional.complete 𝕜 G
local instance Bridges_complete_GPrime : CompleteSpace G' := FiniteDimensional.complete 𝕜 G'

theorem xi_schur (D : E →L[𝕜] G) (L : E →L[𝕜] F) :
    xi D L = gram D - (D ∘L L†) ∘L pinv (gram L) ∘L (D ∘L L†)† := by
  simp only [xi, decoder, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.comp_assoc]

/-- Joint currency determines Xi, independently of a representation of the carrier. -/
theorem xi_eq_of_currencies (D : E →L[𝕜] G) (L : E →L[𝕜] F)
    (D' : E' →L[𝕜] G) (L' : E' →L[𝕜] F)
    (hD : gram D' = gram D) (hL : gram L' = gram L)
    (hDL : D' ∘L L'† = D ∘L L†) : xi D' L' = xi D L := by
  simp only [xi_schur, hD, hL, hDL]

/-- Exact bridge under the full manuscript's separate transported-currency hypotheses.
The Schur transport and the pseudoinverse comparison are conclusions of the proof. -/
theorem exact_reducing_bridge (D : E →L[𝕜] G) (L : E →L[𝕜] F)
    (D' : E' →L[𝕜] G') (L' : E' →L[𝕜] F')
    (A : F →L[𝕜] F') (B : G →L[𝕜] G') (hA : Faithful A L)
    (hD : gram D' = B ∘L gram D ∘L B†)
    (hL : gram L' = A ∘L gram L ∘L A†)
    (hDL : D' ∘L L'† = B ∘L D ∘L L† ∘L A†) :
    xi D' L' = B ∘L xi D L ∘L B† := by
  have hc : D' ∘L L'† = (B ∘L D) ∘L (A ∘L L)† := by
    simpa only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_assoc] using hDL
  rw [xi_eq_of_currencies (B ∘L D) (A ∘L L) D' L'
    (hD.trans (gram_comp B D).symm) (hL.trans (gram_comp A L).symm) hc,
    dissolving_post_processing, faithful_native_equality D L A hA]

/-- Scalar Young estimate including the actual mixed term. -/
theorem norm_add_sq_young (x y : E) {t : ℝ} (ht : 0 < t) :
    ‖x + y‖ ^ 2 ≤ (1 + t) * ‖x‖ ^ 2 + (1 + t⁻¹) * ‖y‖ ^ 2 := by
  have hn : ‖x + y‖ ^ 2 ≤ (‖x‖ + ‖y‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2
  have hs := sq_nonneg (t * ‖x‖ - ‖y‖)
  have htinv : t * t⁻¹ = 1 := mul_inv_cancel₀ ht.ne'
  have haux : 2 * ‖x‖ * ‖y‖ ≤ t * ‖x‖ ^ 2 + t⁻¹ * ‖y‖ ^ 2 := by
    apply (mul_le_mul_iff_right₀ ht).mp
    nlinarith [sq_nonneg ‖y‖]
  nlinarith

/-- Young's operator bound does not assume that currencies add. -/
theorem gram_add_young (X Y : E →L[𝕜] G) {t : ℝ} (ht : 0 < t) :
    Loewner (gram (X + Y)) (((1 + t : ℝ) : 𝕜) • gram X +
      ((1 + t⁻¹ : ℝ) : 𝕜) • gram Y) := by
  intro z
  rw [gram_quadratic]
  simp only [map_add, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, inner_add_right, inner_smul_right,
    RCLike.mul_re, RCLike.ofReal_re, RCLike.ofReal_im,
    zero_add, zero_mul, sub_zero, gram_quadratic]
  exact norm_add_sq_young ((X†) z) ((Y†) z) ht

/-- The corrected defective-probe estimate, valid without cross-term cancellation. -/
theorem residual_add_young (D R : E →L[𝕜] G) (L : E →L[𝕜] F) {t : ℝ} (ht : 0 < t) :
    Loewner (xi (D + R) L) (((1 + t : ℝ) : 𝕜) • xi D L +
      ((1 + t⁻¹ : ℝ) : 𝕜) • xi R L) := by
  simp only [projection_identity, residualMap, ContinuousLinearMap.add_comp]
  exact gram_add_young _ _ ht

/-- Defective bridge from the actual sum of target and error probes. -/
theorem defective_bridge (D : E →L[𝕜] G) (L : E →L[𝕜] F)
    (D' R : E' →L[𝕜] G') (L' : E' →L[𝕜] F')
    (A : F →L[𝕜] F') (B : G →L[𝕜] G') (hA : Faithful A L)
    (hD : gram D' = B ∘L gram D ∘L B†)
    (hL : gram L' = A ∘L gram L ∘L A†)
    (hDL : D' ∘L L'† = B ∘L D ∘L L† ∘L A†) {t : ℝ} (ht : 0 < t) :
    Loewner (xi (D' + R) L') (((1 + t : ℝ) : 𝕜) • (B ∘L xi D L ∘L B†) +
      ((1 + t⁻¹ : ℝ) : 𝕜) • xi R L') := by
  have h := residual_add_young D' R L' ht
  rw [exact_reducing_bridge D L D' L' A B hA hD hL hDL] at h
  exact h

/-- An isometric carrier restriction preserves a probe currency when it retains
all of that probe's adjoint image. This condition rules out discarded blind spots. -/
theorem isometry_preserves_probe (U : E' →ₗᵢ[𝕜] E) (D : E →L[𝕜] G)
    (hD : D†.range ≤ U.toContinuousLinearMap.range) :
    gram (D ∘L U.toContinuousLinearMap) = gram D := by
  have hu : U.toContinuousLinearMap† ∘L U.toContinuousLinearMap = ContinuousLinearMap.id 𝕜 E' :=
    U.toContinuousLinearMap.norm_map_iff_adjoint_comp_self.mp U.norm_map
  have hd : U.toContinuousLinearMap ∘L U.toContinuousLinearMap† ∘L D† = D† := by
    ext z
    obtain ⟨x, hx⟩ := hD ⟨z, rfl⟩
    change U x = (D†) z at hx
    change U ((U.toContinuousLinearMap†) ((D†) z)) = (D†) z
    rw [← hx]
    have hh := congrArg (fun T : E' →L[𝕜] E' => T x) hu
    change (U.toContinuousLinearMap†) (U x) = x at hh
    rw [hh]
  simp only [gram, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_assoc]
  rw [hd]

omit [FiniteDimensional 𝕜 G] in
/-- Retaining the native adjoint image also preserves all target/native cross currencies. -/
theorem isometry_preserves_cross (U : E' →ₗᵢ[𝕜] E) (D : E →L[𝕜] G) (L : E →L[𝕜] F)
    (hL : L†.range ≤ U.toContinuousLinearMap.range) :
    (D ∘L U.toContinuousLinearMap) ∘L (L ∘L U.toContinuousLinearMap)† = D ∘L L† := by
  have hu : U.toContinuousLinearMap† ∘L U.toContinuousLinearMap = ContinuousLinearMap.id 𝕜 E' :=
    U.toContinuousLinearMap.norm_map_iff_adjoint_comp_self.mp U.norm_map
  ext z
  obtain ⟨x, hx⟩ := hL ⟨z, rfl⟩
  change U x = (L†) z at hx
  simp only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply]
  rw [← hx]
  have hh := congrArg (fun T : E' →L[𝕜] E' => T x) hu
  change (U.toContinuousLinearMap†) (U x) = x at hh
  rw [hh]
  rfl

/-- A geometric sufficient condition for exact residual transfer. All currency identities
are derived, rather than supplied; non-surjective isometries are allowed. -/
theorem geometric_reducing_bridge (U : E' →ₗᵢ[𝕜] E) (D : E →L[𝕜] G) (L : E →L[𝕜] F)
    (hD : D†.range ≤ U.toContinuousLinearMap.range)
    (hL : L†.range ≤ U.toContinuousLinearMap.range) :
    xi (D ∘L U.toContinuousLinearMap) (L ∘L U.toContinuousLinearMap) = xi D L :=
  xi_eq_of_currencies D L _ _ (isometry_preserves_probe U D hD)
    (isometry_preserves_probe U L hL) (isometry_preserves_cross U D L hL)

end SixBirdsNeedles.XiCore
