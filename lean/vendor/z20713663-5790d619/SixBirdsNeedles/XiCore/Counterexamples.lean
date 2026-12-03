import SixBirdsNeedles.XiCore.Residual

/-! False-target controls exercise the actual Xi construction. -/
noncomputable section
open scoped InnerProduct
namespace SixBirdsNeedles.XiCore.Counterexamples

abbrev I : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ

/-- Actual Xi currencies do not add under addition of target probes. -/
theorem residual_addition_is_false :
    xi (I + I) (0 : ℝ →L[ℝ] ℝ) ≠ xi I (0 : ℝ →L[ℝ] ℝ) + xi I (0 : ℝ →L[ℝ] ℝ) := by
  intro h
  have hh := congrArg (fun T : ℝ →L[ℝ] ℝ => T 1) h
  norm_num [xi, decoder, gram, I] at hh

/-- A positive unnormalized quadratic violation has no finite maximum. -/
theorem unnormalized_violation_unbounded (R : ℝ) :
    ∃ z : ℝ, R < z * (xi I (0 : ℝ →L[ℝ] ℝ) z) := by
  refine ⟨|R| + 1, ?_⟩
  simp only [xi, decoder, gram, I, map_zero, ContinuousLinearMap.comp_zero,
    ContinuousLinearMap.zero_comp, sub_zero, ContinuousLinearMap.adjoint_id,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
  nlinarith [abs_nonneg R, le_abs_self R]

/-- An isometry can discard an entire source residual. The Hilbert-space
isometry condition is carried by the type, not assumed by an unchecked predicate. -/
theorem isometry_alone_does_not_transport :
    ∃ U : (⊥ : Submodule ℝ ℝ) →ₗᵢ[ℝ] ℝ,
      xi (I ∘L U.toContinuousLinearMap) (0 : (⊥ : Submodule ℝ ℝ) →L[ℝ] ℝ) ≠
        xi I (0 : ℝ →L[ℝ] ℝ) := by
  let U : (⊥ : Submodule ℝ ℝ) →ₗᵢ[ℝ] ℝ := (⊥ : Submodule ℝ ℝ).subtypeₗᵢ
  have hu : U.toContinuousLinearMap = 0 := by
    ext x
    exact x.property
  refine ⟨U, ?_⟩
  intro h
  rw [hu] at h
  have hh := congrArg (fun T : ℝ →L[ℝ] ℝ => T 1) h
  norm_num [xi, decoder, gram, I] at hh

/-- Xi is the covariance of a projected probe; Xi itself need not be idempotent. -/
theorem residual_is_not_itself_a_projection :
    let X := xi (I + I) (0 : ℝ →L[ℝ] ℝ)
    X ∘L X ≠ X := by
  intro X h
  have hh := congrArg (fun T : ℝ →L[ℝ] ℝ => T 1) h
  norm_num [X, xi, decoder, gram, I] at hh

end SixBirdsNeedles.XiCore.Counterexamples
