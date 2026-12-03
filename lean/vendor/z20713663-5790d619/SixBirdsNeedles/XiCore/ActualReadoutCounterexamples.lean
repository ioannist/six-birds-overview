import SixBirdsNeedles.XiCore.ActualReadout

/-! Calibration: exact native adequacy does not control the realized audit
amplitude or the original target cost. All objects live in one inhabited
real-dimensional audit space. -/

noncomputable section
open scoped InnerProduct InnerProductSpace
namespace SixBirdsNeedles.XiCore.ActualReadoutCounterexamples

private abbrev I : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ

private theorem pinv_I : pinv I = I := by
  symm
  apply pinv_unique I I <;> simp [I]

private theorem legal_I : NullLegal I I := by
  intro x hx
  exact hx

private theorem currency_I : auditCurrency I I = I := by
  rw [auditCurrency, pinv_I]
  simp [I]

private def scaled (t : ℝ) : ℝ →L[ℝ] ℝ := t • I

private theorem scaled_legal (t : ℝ) : NullLegal I (scaled t) := by
  intro x hx
  have hx0 : x = 0 := by simpa [I] using hx
  subst x
  simp [scaled]

private theorem scaled_residual_zero (t : ℝ) :
    auditResidual I (scaled t) (scaled t) = 0 := by
  have h := audit_exact_adequacy I ContinuousLinearMap.isPositive_id
    (scaled t) (scaled t) (scaled_legal t) (scaled_legal t)
  exact h.1.mpr (h.2.1.mpr ⟨I, by simp [I]⟩)

private theorem scaled_native_at_one (t : ℝ) :
    RCLike.re ⟪(1 : ℝ), (auditCurrency I (scaled t)) 1⟫_ℝ = t ^ 2 := by
  simp [auditCurrency, pinv_I, scaled, I, pow_two]

/-- The adequacy residual vanishes identically when native and target probes
coincide. -/
theorem residual_zero : auditResidual I I I = 0 := by
  have h := audit_exact_adequacy I ContinuousLinearMap.isPositive_id I I legal_I legal_I
  apply h.1.mpr
  apply h.2.1.mpr
  exact ⟨I, by simp [I]⟩

/-- Even with zero Xi residual and unit native operator currency, the
realized native contribution and actual target response have no uniform
bound when the input audit amplitude is unrestricted. -/
theorem exact_native_unbounded_actual_cost :
    auditResidual I I I = 0 ∧
    auditCurrency I I = I ∧
    ∀ B : ℝ, ∃ u : ℝ,
      B < auditCost I u *
        RCLike.re ⟪(1 : ℝ), (auditCurrency I I) 1⟫_ℝ ∧
      B < ‖I u‖ ^ 2 := by
  refine ⟨residual_zero, currency_I, ?_⟩
  intro B
  refine ⟨|B| + 1, ?_⟩
  rw [currency_I]
  norm_num [auditCost, I, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ |B| + 1)]
  nlinarith [abs_nonneg B, le_abs_self B]

/-- A stronger calibration holds with the realized input fixed at `1`:
the native probe itself can have arbitrarily large exact (zero-residual)
currency. Thus controlling the actual audit amplitude alone is insufficient. -/
theorem zero_residual_unbounded_native_currency :
    ∀ B : ℝ, ∃ t : ℝ,
      auditResidual I (scaled t) (scaled t) = 0 ∧
      B < RCLike.re ⟪(1 : ℝ), (auditCurrency I (scaled t)) 1⟫_ℝ ∧
      B < ‖(scaled t) (1 : ℝ)‖ ^ 2 := by
  intro B
  refine ⟨|B| + 1, scaled_residual_zero _, ?_, ?_⟩
  · rw [scaled_native_at_one]
    nlinarith [abs_nonneg B, le_abs_self B]
  · simp [scaled, I, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ |B| + 1)]
    nlinarith [abs_nonneg B, le_abs_self B]

theorem no_uniform_native_cap_under_exact_adequacy :
    ¬ ∃ cap : ℝ, ∀ t : ℝ,
      RCLike.re ⟪(1 : ℝ), (auditCurrency I (scaled t)) 1⟫_ℝ ≤ cap := by
  rintro ⟨cap, hcap⟩
  obtain ⟨t, _, ht, _⟩ := zero_residual_unbounded_native_currency cap
  exact (not_le.mpr ht) (hcap t)

theorem no_uniform_actual_audit_cap :
    ¬ ∃ cap : ℝ, ∀ u : ℝ, auditCost I u ≤ cap := by
  rintro ⟨cap, hcap⟩
  obtain ⟨u, hu, _⟩ := exact_native_unbounded_actual_cost.2.2 cap
  have hone : RCLike.re ⟪(1 : ℝ), (auditCurrency I I) 1⟫_ℝ = 1 := by
    rw [currency_I]
    norm_num [I]
  rw [hone, mul_one] at hu
  exact (not_le.mpr hu) (hcap u)

end SixBirdsNeedles.XiCore.ActualReadoutCounterexamples
