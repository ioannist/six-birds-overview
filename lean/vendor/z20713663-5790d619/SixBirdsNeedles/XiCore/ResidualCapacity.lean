import SixBirdsNeedles.XiCore.Capacity

/-! The original-energy variational meaning of the adequacy residual. -/
noncomputable section
open scoped InnerProduct InnerProductSpace
namespace SixBirdsNeedles.XiCore
variable {𝕜 E F G : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [FiniteDimensional 𝕜 G]
local instance ResidualCapacity_complete_E : CompleteSpace E := FiniteDimensional.complete 𝕜 E
local instance ResidualCapacity_complete_F : CompleteSpace F := FiniteDimensional.complete 𝕜 F
local instance ResidualCapacity_complete_G : CompleteSpace G := FiniteDimensional.complete 𝕜 G

/-- The residual is exactly the attainable response hidden from the native probe. -/
theorem audit_residual_capacity (C : E →L[𝕜] E) (hC : C.IsPositive)
    (D : E →L[𝕜] G) (L : E →L[𝕜] F)
    (hD : NullLegal C D) (hL : NullLegal C L) (z : G) :
    ∃ x, L x = 0 ∧ auditCost C x ≤ 1 ∧
      ‖inner 𝕜 z (D x)‖ ^ 2 = RCLike.re ⟪z, auditResidual C D L z⟫_𝕜 ∧
      ∀ u, L u = 0 → auditCost C u ≤ 1 →
        ‖inner 𝕜 z (D u)‖ ^ 2 ≤ RCLike.re ⟪z, auditResidual C D L z⟫_𝕜 := by
  let Q := energyFactor C hC
  let TD := Q.scaled D
  let TL := Q.scaled L
  let R := residualMap TD TL
  let w := (R†) z
  have hk : RCLike.re ⟪z, auditResidual C D L z⟫_𝕜 = ‖w‖ ^ 2 := by
    rw [← Q.scaled_residual, projection_identity, gram_quadratic]
  have hwker : w ∈ TL.ker := by
    change ((TD ∘L TL.ker.starProjection)†) z ∈ TL.ker
    rw [ContinuousLinearMap.adjoint_comp, adjoint_projection]
    exact TL.ker.starProjection_apply_mem _
  have hinner (v : EuclideanSpace 𝕜 (Fin Q.dimension)) (hv : v ∈ TL.ker) :
      inner 𝕜 z (TD v) = inner 𝕜 w v := by
    have hp := Submodule.starProjection_eq_self_iff.mpr hv
    calc
      inner 𝕜 z (TD v) = inner 𝕜 z (R v) := by simp only [R, residualMap,
        ContinuousLinearMap.comp_apply, hp]
      _ = inner 𝕜 w v := by rw [← R.adjoint_inner_left]
  have hbound (u : E) (hLu : L u = 0) (hu : auditCost C u ≤ 1) :
      ‖inner 𝕜 z (D u)‖ ^ 2 ≤ RCLike.re ⟪z, auditResidual C D L z⟫_𝕜 := by
    let v := (Q.synthesis†) u
    have hv : v ∈ TL.ker := by
      change TL v = 0
      exact (Q.scaled_analysis L hL u).trans hLu
    have hi : inner 𝕜 z (D u) = inner 𝕜 w v := by
      rw [← Q.scaled_analysis D hD u]
      exact hinner v hv
    rw [hi, hk]
    rw [Q.cost_eq_norm] at hu
    have hn := pow_le_pow_left₀ (norm_nonneg _)
      (norm_inner_le_norm (𝕜 := 𝕜) w v) 2
    have hm := mul_le_mul_of_nonneg_left hu (sq_nonneg ‖w‖)
    nlinarith
  by_cases hw : w = 0
  · refine ⟨0, by simp, by simp [auditCost], ?_, hbound⟩
    simp [hk, hw]
  · let v := ((‖w‖⁻¹ : ℝ) : 𝕜) • w
    have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
    have hv : ‖v‖ = 1 := by simp [v, norm_smul, hn]
    have hvker : v ∈ TL.ker := by
      exact TL.ker.smul_mem _ hwker
    refine ⟨Q.coordinates v, ?_, ?_, ?_, hbound⟩
    · change TL v = 0
      exact hvker
    · rw [Q.cost_eq_norm]
      change ‖(Q.synthesis†) (pinv (Q.synthesis†) v)‖ ^ 2 ≤ 1
      rw [apply_pinv]
      have hb := pow_le_pow_left₀ (norm_nonneg _)
        ((Q.synthesis†).range.norm_starProjection_apply_le v) 2
      simpa only [hv, one_pow] using hb
    · change ‖inner 𝕜 z (TD v)‖ ^ 2 = _
      rw [hinner v hvker, hk]
      change ‖inner 𝕜 w (((‖w‖⁻¹ : ℝ) : 𝕜) • w)‖ ^ 2 = ‖w‖ ^ 2
      rw [inner_smul_right, inner_self_eq_norm_sq_to_K, norm_mul]
      simp [hn, pow_two]

end SixBirdsNeedles.XiCore
