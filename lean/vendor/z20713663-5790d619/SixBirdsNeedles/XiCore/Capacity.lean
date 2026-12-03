import SixBirdsNeedles.XiCore.AuditResidual

/-! The variational clause inside the full manuscript's probe-currency definition. -/
noncomputable section
open scoped InnerProduct InnerProductSpace ENNReal
namespace SixBirdsNeedles.XiCore
variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
local instance Capacity_complete_E : CompleteSpace E := FiniteDimensional.complete 𝕜 E
local instance Capacity_complete_F : CompleteSpace F := FiniteDimensional.complete 𝕜 F

/-- Squared scalar response attainable with at most one unit of audit cost. -/
def auditCapacity (C : E →L[𝕜] E) (P : E →L[𝕜] F) (y : F) : ℝ≥0∞ :=
  ⨆ x : {x : E // auditCost C x ≤ 1}, ENNReal.ofReal (‖inner 𝕜 y (P x)‖ ^ 2)

/-- Capacity is attained, and all original-carrier competitors obey the currency bound. -/
theorem capacity_attained (C : E →L[𝕜] E) (hC : C.IsPositive)
    (P : E →L[𝕜] F) (hP : NullLegal C P) (y : F) :
    ∃ x, auditCost C x ≤ 1 ∧ ‖inner 𝕜 y (P x)‖ ^ 2 =
      RCLike.re ⟪y, auditCurrency C P y⟫_𝕜 ∧
      ∀ u, auditCost C u ≤ 1 → ‖inner 𝕜 y (P u)‖ ^ 2 ≤
        RCLike.re ⟪y, auditCurrency C P y⟫_𝕜 := by
  let Q := energyFactor C hC
  let T := Q.scaled P
  let w := (T†) y
  have hk : RCLike.re ⟪y, auditCurrency C P y⟫_𝕜 = ‖w‖ ^ 2 := by
    rw [auditCurrency, ← Q.scaled_currency, gram_quadratic]
  have hbound (u : E) (hu : auditCost C u ≤ 1) :
      ‖inner 𝕜 y (P u)‖ ^ 2 ≤ RCLike.re ⟪y, auditCurrency C P y⟫_𝕜 := by
    have hi : inner 𝕜 y (P u) = inner 𝕜 w ((Q.synthesis†) u) := by
      rw [show w = (T†) y from rfl, ContinuousLinearMap.adjoint_inner_left]
      rw [show T = Q.scaled P from rfl, Q.scaled_analysis P hP]
    rw [hi, hk]
    rw [Q.cost_eq_norm] at hu
    have hn := pow_le_pow_left₀ (norm_nonneg _)
      (norm_inner_le_norm (𝕜 := 𝕜) w ((Q.synthesis†) u)) 2
    have hm := mul_le_mul_of_nonneg_left hu (sq_nonneg ‖w‖)
    nlinarith
  by_cases hw : w = 0
  · refine ⟨0, by simp [auditCost], ?_, hbound⟩
    simp [hk, hw]
  · let v := ((‖w‖⁻¹ : ℝ) : 𝕜) • w
    have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
    have hv : ‖v‖ = 1 := by simp [v, norm_smul, hn]
    refine ⟨Q.coordinates v, ?_, ?_, hbound⟩
    · rw [Q.cost_eq_norm]
      change ‖(Q.synthesis†) (pinv (Q.synthesis†) v)‖ ^ 2 ≤ 1
      rw [apply_pinv]
      have hb := pow_le_pow_left₀ (norm_nonneg _)
        ((Q.synthesis†).range.norm_starProjection_apply_le v) 2
      simpa only [hv, one_pow] using hb
    · change ‖inner 𝕜 y (T v)‖ ^ 2 = _
      rw [← T.adjoint_inner_left, hk]
      change ‖inner 𝕜 w (((‖w‖⁻¹ : ℝ) : 𝕜) • w)‖ ^ 2 = ‖w‖ ^ 2
      rw [inner_smul_right, inner_self_eq_norm_sq_to_K, norm_mul]
      simp [hn, pow_two]

/-- Exact variational capacity on the original carrier, including singular energies. -/
theorem capacity_eq_currency (C : E →L[𝕜] E) (hC : C.IsPositive)
    (P : E →L[𝕜] F) (hP : NullLegal C P) (y : F) :
    auditCapacity C P y = ENNReal.ofReal (RCLike.re ⟪y, auditCurrency C P y⟫_𝕜) := by
  obtain ⟨x, hx, heq, hbound⟩ := capacity_attained C hC P hP y
  apply le_antisymm
  · apply iSup_le
    intro u
    exact ENNReal.ofReal_le_ofReal (hbound u u.property)
  · exact le_iSup_of_le ⟨x, hx⟩ (le_of_eq (congrArg ENNReal.ofReal heq.symm))

end SixBirdsNeedles.XiCore
