import SixBirdsNeedles.XiCore.SharpRestriction
import SixBirdsNeedles.XiCore.AuditProcessing
import SixBirdsNeedles.XiCore.CoerciveReturn

/-! Quantitative target-coupled repair, deriving contraction from probe geometry. -/
noncomputable section
open scoped InnerProduct InnerProductSpace
namespace SixBirdsNeedles.XiCore
variable {𝕜 E F G H : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [FiniteDimensional 𝕜 G]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [FiniteDimensional 𝕜 H]
local instance QuantitativeRepair_complete_E : CompleteSpace E := FiniteDimensional.complete 𝕜 E
local instance QuantitativeRepair_complete_F : CompleteSpace F := FiniteDimensional.complete 𝕜 F
local instance QuantitativeRepair_complete_G : CompleteSpace G := FiniteDimensional.complete 𝕜 G
local instance QuantitativeRepair_complete_H : CompleteSpace H := FiniteDimensional.complete 𝕜 H

/-- A lower projection bound on target directions gives a quantitative residual bound. -/
theorem residual_contraction_of_capture (T : E →L[𝕜] G) (V : E →L[𝕜] H) (α : ℝ)
    (hcapture : ∀ x ∈ T†.range, α * ‖x‖ ^ 2 ≤ ‖V.kerᗮ.starProjection x‖ ^ 2) :
    Loewner (xi T V) (((1 - α : ℝ) : 𝕜) • gram T) := by
  intro z
  rw [projection_identity, gram_quadratic]
  simp only [residualMap, ContinuousLinearMap.adjoint_comp, adjoint_projection,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply, inner_smul_right,
    RCLike.mul_re, RCLike.ofReal_re, RCLike.ofReal_im, zero_mul, sub_zero, gram_quadratic]
  have hc := hcapture ((T†) z) ⟨z, rfl⟩
  have hs := Submodule.norm_sq_eq_add_norm_sq_starProjection ((T†) z) V.ker
  nlinarith

/-- Adding probes contracts Xi when their new directions uniformly capture its target support. -/
theorem extension_contraction_of_capture (D : E →L[𝕜] G) (L : E →L[𝕜] F)
    (M : E →L[𝕜] H) (α : ℝ)
    (hcapture : ∀ x ∈ (residualMap D L)†.range,
      α * ‖x‖ ^ 2 ≤ ‖(residualMap M L).kerᗮ.starProjection x‖ ^ 2) :
    Loewner (xi D (joint L M)) (((1 - α : ℝ) : 𝕜) • xi D L) := by
  rw [iterated_residual, projection_identity D L]
  exact residual_contraction_of_capture _ _ α hcapture

omit [FiniteDimensional 𝕜 H] in
/-- Primitive lower/upper probe bounds imply capture, with an explicit conditioning ratio. -/
theorem capture_of_probe_bounds (T : E →L[𝕜] G) (V : E →L[𝕜] H)
    {c K : ℝ} (hc : 0 < c) (hK : 0 < K) (hupper : ‖V‖ ≤ K)
    (hlower : ∀ x ∈ T†.range, c * ‖x‖ ≤ ‖V x‖) :
    ∀ x ∈ T†.range, (c / K) ^ 2 * ‖x‖ ^ 2 ≤ ‖V.kerᗮ.starProjection x‖ ^ 2 := by
  intro x hx
  have hb : c * ‖x‖ ≤ K * ‖V.kerᗮ.starProjection x‖ := calc
    c * ‖x‖ ≤ ‖V x‖ := hlower x hx
    _ = ‖V (V.kerᗮ.starProjection x)‖ := congrArg norm (apply_project_ker_orthogonal V x).symm
    _ ≤ ‖V‖ * ‖V.kerᗮ.starProjection x‖ := V.le_opNorm _
    _ ≤ K * ‖V.kerᗮ.starProjection x‖ := mul_le_mul_of_nonneg_right hupper (norm_nonneg _)
  have hd : c / K * ‖x‖ ≤ ‖V.kerᗮ.starProjection x‖ := by
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ hK).mpr (by simpa [mul_comm] using hb)
  have hs := pow_le_pow_left₀ (mul_nonneg (div_nonneg hc.le hK.le) (norm_nonneg _)) hd 2
  simpa only [mul_pow] using hs

/-- A checked conditioning ratio derives the contraction coefficient used in a ladder. -/
theorem extension_contraction_of_probe_bounds (D : E →L[𝕜] G) (L : E →L[𝕜] F)
    (M : E →L[𝕜] H) {c K : ℝ} (hc : 0 < c) (hK : 0 < K)
    (hupper : ‖residualMap M L‖ ≤ K)
    (hlower : ∀ x ∈ (residualMap D L)†.range, c * ‖x‖ ≤ ‖residualMap M L x‖) :
    Loewner (xi D (joint L M)) (((1 - (c / K) ^ 2 : ℝ) : 𝕜) • xi D L) :=
  extension_contraction_of_capture D L M _ (capture_of_probe_bounds _ _ hc hK hupper hlower)

/-- The derived coefficient is a legitimate strict-contraction fraction when c ≤ K. -/
theorem contraction_ratio_bounds {c K : ℝ} (hc : 0 < c) (hK : 0 < K) (hcK : c ≤ K) :
    0 < (c / K) ^ 2 ∧ (c / K) ^ 2 ≤ 1 := by
  have hp := div_pos hc hK
  have hle : c / K ≤ 1 := (div_le_one hK).mpr hcK
  constructor
  · positivity
  · nlinarith

/-- Original-energy public endpoint: the primitive bounds are checked in constructed energy coordinates. -/
theorem audit_extension_contraction (C : E →L[𝕜] E) (hC : C.IsPositive)
    (D : E →L[𝕜] G) (L : E →L[𝕜] F) (M : E →L[𝕜] H)
    {c K : ℝ} (hc : 0 < c) (hK : 0 < K)
    (hupper : ‖residualMap ((energyFactor C hC).scaled M) ((energyFactor C hC).scaled L)‖ ≤ K)
    (hlower : ∀ x ∈ (residualMap ((energyFactor C hC).scaled D)
      ((energyFactor C hC).scaled L))†.range,
      c * ‖x‖ ≤ ‖residualMap ((energyFactor C hC).scaled M) ((energyFactor C hC).scaled L) x‖) :
    Loewner (auditResidual C D (joint L M))
      (((1 - (c / K) ^ 2 : ℝ) : 𝕜) • auditResidual C D L) := by
  let Q := energyFactor C hC
  rw [← Q.scaled_residual, ← Q.scaled_residual, Q.scaled_joint]
  exact extension_contraction_of_probe_bounds _ _ _ hc hK hupper hlower

/-- A qualitative, finite-dimensional geometric test supplies a strict contraction fraction.
Uniformity of the resulting fractions along a ladder is a separate quantitative question. -/
theorem exists_extension_contraction (D : E →L[𝕜] G) (L : E →L[𝕜] F) (M : E →L[𝕜] H)
    (hfaithful : ∀ x ∈ (residualMap D L)†.range, residualMap M L x = 0 → x = 0) :
    ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧
      Loewner (xi D (joint L M)) (((1 - α : ℝ) : 𝕜) • xi D L) := by
  obtain ⟨c, hc, hlower⟩ := exists_support_coercivity (residualMap M L)
    ((residualMap D L)†.range) hfaithful
  let K := max c ‖residualMap M L‖ + 1
  have hK : 0 < K := by dsimp [K]; linarith [le_max_left c ‖residualMap M L‖]
  have hcK : c ≤ K := by dsimp [K]; linarith [le_max_left c ‖residualMap M L‖]
  have hu : ‖residualMap M L‖ ≤ K := by dsimp [K]; linarith [le_max_right c ‖residualMap M L‖]
  obtain ⟨hpos, hle⟩ := contraction_ratio_bounds hc hK hcK
  exact ⟨(c / K) ^ 2, hpos, hle,
    extension_contraction_of_probe_bounds D L M hc hK hu hlower⟩

/-- The capture projection is exactly the orthogonal projection onto the adjoint range. -/
theorem capture_projection_eq_range_adjoint (V : E →L[𝕜] H) :
    V.kerᗮ.starProjection = V.adjoint.range.starProjection := by
  have hrange : V.kerᗮ = V.adjoint.range := by
    rw [ContinuousLinearMap.orthogonal_ker, Submodule.topologicalClosure_eq_self]
  exact congrArg (fun S : Submodule 𝕜 E => S.starProjection) hrange

/-- The projection capture bound is necessary and sufficient, for every real coefficient. -/
theorem residual_contraction_iff_capture (T : E →L[𝕜] G) (V : E →L[𝕜] H) (α : ℝ) :
    Loewner (xi T V) (((1 - α : ℝ) : 𝕜) • gram T) ↔
      ∀ x ∈ T.adjoint.range, α * ‖x‖ ^ 2 ≤ ‖V.kerᗮ.starProjection x‖ ^ 2 := by
  constructor
  · intro h x hx
    obtain ⟨z, rfl⟩ := hx
    have hh := h z
    rw [projection_identity, gram_quadratic] at hh
    simp only [residualMap, ContinuousLinearMap.adjoint_comp, adjoint_projection,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply, inner_smul_right,
      RCLike.mul_re, RCLike.ofReal_re, RCLike.ofReal_im, zero_mul, sub_zero,
      gram_quadratic] at hh
    have hs := Submodule.norm_sq_eq_add_norm_sq_starProjection ((T.adjoint) z) V.ker
    change α * ‖T.adjoint z‖ ^ 2 ≤ ‖V.kerᗮ.starProjection (T.adjoint z)‖ ^ 2
    nlinarith
  · exact residual_contraction_of_capture T V α

/-- Exact criterion for contraction by the genuinely new part of the added probe. -/
theorem extension_contraction_iff_capture (D : E →L[𝕜] G) (L : E →L[𝕜] F)
    (M : E →L[𝕜] H) (α : ℝ) :
    Loewner (xi D (joint L M)) (((1 - α : ℝ) : 𝕜) • xi D L) ↔
      ∀ x ∈ (residualMap D L).adjoint.range,
        α * ‖x‖ ^ 2 ≤ ‖(residualMap M L).kerᗮ.starProjection x‖ ^ 2 := by
  rw [iterated_residual, projection_identity D L]
  exact residual_contraction_iff_capture _ _ α

/-- Equivalent response-vector form of the exact capture criterion. -/
theorem extension_contraction_iff_capture_adjoint (D : E →L[𝕜] G) (L : E →L[𝕜] F)
    (M : E →L[𝕜] H) (α : ℝ) :
    Loewner (xi D (joint L M)) (((1 - α : ℝ) : 𝕜) • xi D L) ↔
      ∀ z : G, α * ‖(residualMap D L).adjoint z‖ ^ 2 ≤
        ‖(residualMap M L).kerᗮ.starProjection ((residualMap D L).adjoint z)‖ ^ 2 := by
  rw [extension_contraction_iff_capture]
  exact ⟨fun h z => h _ ⟨z, rfl⟩, fun h x ⟨z, hz⟩ => hz ▸ h z⟩

omit [FiniteDimensional 𝕜 H] in
/-- Positive capture excludes every nonzero target direction in the new-probe kernel. -/
theorem kernel_inf_range_eq_bot_of_capture (T : E →L[𝕜] G) (V : E →L[𝕜] H)
    {α : ℝ} (hα : 0 < α)
    (hcapture : ∀ x ∈ T.adjoint.range, α * ‖x‖ ^ 2 ≤ ‖V.kerᗮ.starProjection x‖ ^ 2) :
    V.ker ⊓ T.adjoint.range = ⊥ := by
  apply (Submodule.eq_bot_iff _).mpr
  intro x hx
  have hp : V.kerᗮ.starProjection x = 0 := by
    apply (Submodule.starProjection_apply_eq_zero_iff (K := V.kerᗮ)).mpr
    simpa only [Submodule.orthogonal_orthogonal] using hx.1
  have hc := hcapture x hx.2
  rw [hp, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hc
  have hmul : α * ‖x‖ ^ 2 = 0 :=
    le_antisymm hc (mul_nonneg hα.le (sq_nonneg _))
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hmul).resolve_left hα.ne'))

/-- In finite dimension, a strict subunit contraction exists exactly when the
new probe has trivial kernel on the target residual's adjoint range.
The zero-target case is included without a nontriviality assumption. -/
theorem exists_extension_contraction_bounded_iff_kernel_inf_eq_bot
    (D : E →L[𝕜] G) (L : E →L[𝕜] F) (M : E →L[𝕜] H) :
    (∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧
      Loewner (xi D (joint L M)) (((1 - α : ℝ) : 𝕜) • xi D L)) ↔
      (residualMap M L).ker ⊓ (residualMap D L).adjoint.range = ⊥ := by
  constructor
  · rintro ⟨α, hα, _, hcontract⟩
    exact kernel_inf_range_eq_bot_of_capture _ _ hα
      ((extension_contraction_iff_capture D L M α).mp hcontract)
  · intro hker
    apply exists_extension_contraction D L M
    intro x hx hv
    have hin : x ∈ (residualMap M L).ker ⊓ (residualMap D L).adjoint.range := ⟨hv, hx⟩
    rw [hker] at hin
    exact hin

/-- Removing the upper restriction on the coefficient gives the same exact existence criterion. -/
theorem exists_extension_contraction_iff_kernel_inf_eq_bot
    (D : E →L[𝕜] G) (L : E →L[𝕜] F) (M : E →L[𝕜] H) :
    (∃ α : ℝ, 0 < α ∧
      Loewner (xi D (joint L M)) (((1 - α : ℝ) : 𝕜) • xi D L)) ↔
      (residualMap M L).ker ⊓ (residualMap D L).adjoint.range = ⊥ := by
  constructor
  · rintro ⟨α, hα, hcontract⟩
    exact kernel_inf_range_eq_bot_of_capture _ _ hα
      ((extension_contraction_iff_capture D L M α).mp hcontract)
  · intro hker
    obtain ⟨α, hα, _, hcontract⟩ :=
      (exists_extension_contraction_bounded_iff_kernel_inf_eq_bot D L M).mpr hker
    exact ⟨α, hα, hcontract⟩

/-- Original-energy exact contraction criterion in constructed energy coordinates.
No restriction on the real coefficient is necessary. -/
theorem audit_extension_contraction_iff_capture (C : E →L[𝕜] E) (hC : C.IsPositive)
    (D : E →L[𝕜] G) (L : E →L[𝕜] F) (M : E →L[𝕜] H) (α : ℝ) :
    Loewner (auditResidual C D (joint L M))
      (((1 - α : ℝ) : 𝕜) • auditResidual C D L) ↔
      ∀ x ∈ (residualMap ((energyFactor C hC).scaled D)
        ((energyFactor C hC).scaled L)).adjoint.range,
        α * ‖x‖ ^ 2 ≤ ‖(residualMap ((energyFactor C hC).scaled M)
          ((energyFactor C hC).scaled L)).kerᗮ.starProjection x‖ ^ 2 := by
  let Q := energyFactor C hC
  rw [← Q.scaled_residual, ← Q.scaled_residual, Q.scaled_joint]
  exact extension_contraction_iff_capture _ _ _ α

/-- Original-energy exact criterion quantified over arbitrary target response vectors. -/
theorem audit_extension_contraction_iff_capture_adjoint (C : E →L[𝕜] E) (hC : C.IsPositive)
    (D : E →L[𝕜] G) (L : E →L[𝕜] F) (M : E →L[𝕜] H) (α : ℝ) :
    Loewner (auditResidual C D (joint L M))
      (((1 - α : ℝ) : 𝕜) • auditResidual C D L) ↔
      ∀ z : G, α * ‖(residualMap ((energyFactor C hC).scaled D)
        ((energyFactor C hC).scaled L)).adjoint z‖ ^ 2 ≤
        ‖(residualMap ((energyFactor C hC).scaled M)
          ((energyFactor C hC).scaled L)).kerᗮ.starProjection
          ((residualMap ((energyFactor C hC).scaled D)
            ((energyFactor C hC).scaled L)).adjoint z)‖ ^ 2 := by
  let Q := energyFactor C hC
  rw [← Q.scaled_residual, ← Q.scaled_residual, Q.scaled_joint]
  exact extension_contraction_iff_capture_adjoint _ _ _ α

/-- Original-energy exact existence criterion, with a legitimate coefficient in (0,1]. -/
theorem exists_audit_extension_contraction_bounded_iff_kernel_inf_eq_bot
    (C : E →L[𝕜] E) (hC : C.IsPositive)
    (D : E →L[𝕜] G) (L : E →L[𝕜] F) (M : E →L[𝕜] H) :
    (∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧ Loewner (auditResidual C D (joint L M))
      (((1 - α : ℝ) : 𝕜) • auditResidual C D L)) ↔
      (residualMap ((energyFactor C hC).scaled M) ((energyFactor C hC).scaled L)).ker ⊓
        (residualMap ((energyFactor C hC).scaled D) ((energyFactor C hC).scaled L)).adjoint.range = ⊥ := by
  let Q := energyFactor C hC
  simp only [← Q.scaled_residual, Q.scaled_joint]
  exact exists_extension_contraction_bounded_iff_kernel_inf_eq_bot _ _ _

/-- Original-energy exact existence criterion for an arbitrary positive contraction coefficient. -/
theorem exists_audit_extension_contraction_iff_kernel_inf_eq_bot
    (C : E →L[𝕜] E) (hC : C.IsPositive)
    (D : E →L[𝕜] G) (L : E →L[𝕜] F) (M : E →L[𝕜] H) :
    (∃ α : ℝ, 0 < α ∧ Loewner (auditResidual C D (joint L M))
      (((1 - α : ℝ) : 𝕜) • auditResidual C D L)) ↔
      (residualMap ((energyFactor C hC).scaled M) ((energyFactor C hC).scaled L)).ker ⊓
        (residualMap ((energyFactor C hC).scaled D) ((energyFactor C hC).scaled L)).adjoint.range = ⊥ := by
  let Q := energyFactor C hC
  simp only [← Q.scaled_residual, Q.scaled_joint]
  exact exists_extension_contraction_iff_kernel_inf_eq_bot _ _ _

end SixBirdsNeedles.XiCore
