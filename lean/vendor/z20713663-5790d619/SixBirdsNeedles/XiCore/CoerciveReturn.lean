import SixBirdsNeedles.XiCore.OperatorLadders

/-! Constructed return from coercivity only on the support relevant to the residual. -/
noncomputable section
open scoped InnerProduct InnerProductSpace Topology
open Filter
namespace SixBirdsNeedles.XiCore
variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
local instance CoerciveReturn_complete_E : CompleteSpace E := FiniteDimensional.complete 𝕜 E
local instance CoerciveReturn_complete_F : CompleteSpace F := FiniteDimensional.complete 𝕜 F

/-- A concrete return map: invert the restriction to the relevant support, then include. -/
def supportedReturn (S : E →L[𝕜] F) (M : Submodule 𝕜 E) : F →L[𝕜] E :=
  M.subtypeL ∘L pinv (S ∘L M.subtypeL)

omit [FiniteDimensional 𝕜 F] in
/-- Coercivity constructs a left inverse on M, even when S loses information elsewhere. -/
theorem supportedReturn_apply (S : E →L[𝕜] F) (M : Submodule 𝕜 E) {c : ℝ} (hc : 0 < c)
    (hS : ∀ x ∈ M, c * ‖x‖ ≤ ‖S x‖) (x : E) (hx : x ∈ M) :
    supportedReturn S M (S x) = x := by
  have hk : (S ∘L M.subtypeL).ker = ⊥ := by
    apply le_antisymm _ bot_le
    intro y hy
    change S (y : E) = 0 at hy
    have h := hS y y.property
    rw [hy, norm_zero] at h
    have hn : ‖(y : E)‖ = 0 := by nlinarith [norm_nonneg (y : E)]
    have hz : (y : E) = 0 := norm_eq_zero.mp hn
    exact Subtype.ext hz
  change M.subtypeL (pinv (S ∘L M.subtypeL) ((S ∘L M.subtypeL) ⟨x, hx⟩)) = x
  rw [pinv_apply]
  have hm : (⟨x, hx⟩ : M) ∈ (S ∘L M.subtypeL).kerᗮ := by rw [hk]; simp
  rw [Submodule.starProjection_eq_self_iff.mpr hm]
  rfl

omit [FiniteDimensional 𝕜 F] in
/-- The derived inverse norm is dimension-free; applications must supply their own c. -/
theorem supportedReturn_norm (S : E →L[𝕜] F) (M : Submodule 𝕜 E) {c : ℝ} (hc : 0 < c)
    (hS : ∀ x ∈ M, c * ‖x‖ ≤ ‖S x‖) : ‖supportedReturn S M‖ ≤ c⁻¹ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hc.le)
  intro y
  let x := pinv (S ∘L M.subtypeL) y
  have h := hS x x.property
  have hi : S (x : E) = (S ∘L M.subtypeL).range.starProjection y := apply_pinv (S ∘L M.subtypeL) y
  rw [hi] at h
  have hb := h.trans ((S ∘L M.subtypeL).range.norm_starProjection_apply_le y)
  change ‖(x : E)‖ ≤ c⁻¹ * ‖y‖
  have hd : ‖(x : E)‖ ≤ ‖y‖ / c := (le_div_iff₀ hc).mpr (by simpa [mul_comm] using hb)
  simpa [div_eq_mul_inv, mul_comm] using hd

/-- Exact original-currency return from a constructed support inverse. -/
theorem supported_currency_return (X : E →L[𝕜] E) (hX : IsSelfAdjoint X)
    (S : E →L[𝕜] F) (M : Submodule 𝕜 E) (hM : X.range ≤ M)
    {c : ℝ} (hc : 0 < c) (hS : ∀ x ∈ M, c * ‖x‖ ≤ ‖S x‖) :
    supportedReturn S M ∘L (S ∘L X ∘L S†) ∘L (supportedReturn S M)† = X := by
  have hl : supportedReturn S M ∘L S ∘L X = X := by
    ext x
    exact supportedReturn_apply S M hc hS (X x) (hM ⟨x, rfl⟩)
  have hr : X ∘L S† ∘L (supportedReturn S M)† = X := by
    have h := congrArg ContinuousLinearMap.adjoint hl
    simpa only [ContinuousLinearMap.adjoint_comp, hX.adjoint_eq,
      ContinuousLinearMap.comp_assoc] using h
  simp only [ContinuousLinearMap.comp_assoc]
  rw [← ContinuousLinearMap.comp_assoc (supportedReturn S M) S,
    ← ContinuousLinearMap.comp_assoc (supportedReturn S M ∘L S) X]
  have hl' : (supportedReturn S M ∘L S) ∘L X = X := by
    simpa only [ContinuousLinearMap.comp_assoc] using hl
  rw [hl']
  exact hr

/-- Quantitative return under support coercivity; no left-inverse hypothesis remains. -/
theorem coercive_currency_return_norm (X : E →L[𝕜] E) (hX : IsSelfAdjoint X)
    (S : E →L[𝕜] F) (M : Submodule 𝕜 E) (hM : X.range ≤ M)
    {c : ℝ} (hc : 0 < c) (hS : ∀ x ∈ M, c * ‖x‖ ≤ ‖S x‖) :
    ‖X‖ ≤ (c⁻¹) ^ 2 * ‖S ∘L X ∘L S†‖ := by
  let B := supportedReturn S M
  let Y := S ∘L X ∘L S†
  have hB : ‖B‖ ≤ c⁻¹ := supportedReturn_norm S M hc hS
  calc
    ‖X‖ = ‖B ∘L Y ∘L B†‖ := congrArg norm (supported_currency_return X hX S M hM hc hS).symm
    _ ≤ ‖B‖ * ‖Y ∘L B†‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖B‖ * (‖Y‖ * ‖B†‖) := mul_le_mul_of_nonneg_left
      (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
    _ = ‖B‖ ^ 2 * ‖Y‖ := by rw [LinearIsometryEquiv.norm_map]; ring
    _ ≤ (c⁻¹) ^ 2 * ‖Y‖ := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) hB 2) (norm_nonneg _)

/-- Rates can compensate a deteriorating return constant. Source and response dimensions may vary. -/
theorem varying_space_currency_return
    {En Fn : ℕ → Type*} [∀ n, NormedAddCommGroup (En n)] [∀ n, InnerProductSpace 𝕜 (En n)]
    [∀ n, FiniteDimensional 𝕜 (En n)] [∀ n, NormedAddCommGroup (Fn n)]
    [∀ n, InnerProductSpace 𝕜 (Fn n)] [∀ n, FiniteDimensional 𝕜 (Fn n)]
    (X : ∀ n, En n →L[𝕜] En n) (S : ∀ n, En n →L[𝕜] Fn n)
    (M : ∀ n, Submodule 𝕜 (En n)) (c : ℕ → ℝ)
    (hX : ∀ n, IsSelfAdjoint (X n)) (hM : ∀ n, (X n).range ≤ M n)
    (hc : ∀ n, 0 < c n) (hS : ∀ n x, x ∈ M n → c n * ‖x‖ ≤ ‖S n x‖)
    (hrate : Tendsto (fun n => ((c n)⁻¹) ^ 2 *
      ‖S n ∘L X n ∘L (S n)†‖)
      atTop (𝓝 0)) :
    Tendsto (fun n => ‖X n‖) atTop (𝓝 0) := by
  exact squeeze_zero (fun n => norm_nonneg _) (fun n =>
    coercive_currency_return_norm (X n) (hX n) (S n) (M n) (hM n) (hc n) (hS n)) hrate

/-- A uniform support coercivity constant transfers decay across changing finite spaces. -/
theorem uniform_coercive_currency_return
    {En Fn : ℕ → Type*} [∀ n, NormedAddCommGroup (En n)] [∀ n, InnerProductSpace 𝕜 (En n)]
    [∀ n, FiniteDimensional 𝕜 (En n)] [∀ n, NormedAddCommGroup (Fn n)]
    [∀ n, InnerProductSpace 𝕜 (Fn n)] [∀ n, FiniteDimensional 𝕜 (Fn n)]
    (X : ∀ n, En n →L[𝕜] En n) (S : ∀ n, En n →L[𝕜] Fn n)
    (M : ∀ n, Submodule 𝕜 (En n)) {c : ℝ}
    (hX : ∀ n, IsSelfAdjoint (X n)) (hM : ∀ n, (X n).range ≤ M n)
    (hc : 0 < c) (hS : ∀ n x, x ∈ M n → c * ‖x‖ ≤ ‖S n x‖)
    (hdelivered : Tendsto (fun n => ‖S n ∘L X n ∘L (S n)†‖) atTop (𝓝 0)) :
    Tendsto (fun n => ‖X n‖) atTop (𝓝 0) := by
  apply varying_space_currency_return X S M (fun _ => c) hX hM (fun _ => hc) hS
  simpa only [mul_zero] using hdelivered.const_mul ((c⁻¹) ^ 2)

omit [FiniteDimensional 𝕜 F] in
/-- In each finite-dimensional instance, faithfulness on M supplies a positive coercivity constant.
This is a per-instance existence statement and does not assert a uniform constant for a family. -/
theorem exists_support_coercivity (S : E →L[𝕜] F) (M : Submodule 𝕜 E)
    (hfaithful : ∀ x ∈ M, S x = 0 → x = 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ M, c * ‖x‖ ≤ ‖S x‖ := by
  let T := S ∘L M.subtypeL
  have hk : T.ker = ⊥ := by
    apply le_antisymm _ bot_le
    intro y hy
    exact Subtype.ext (hfaithful y y.property hy)
  have hl (y : M) : pinv T (T y) = y := by
    rw [pinv_apply]
    apply Submodule.starProjection_eq_self_iff.mpr
    rw [hk]
    simp
  have hd : 0 < ‖pinv T‖ + 1 := by positivity
  refine ⟨1 / (‖pinv T‖ + 1), by positivity, ?_⟩
  intro x hx
  have hb : ‖x‖ ≤ ‖pinv T‖ * ‖S x‖ := by
    have hh := (pinv T).le_opNorm (T ⟨x, hx⟩)
    rw [hl] at hh
    exact hh
  rw [div_mul_eq_mul_div, one_mul]
  apply (div_le_iff₀ hd).mpr
  nlinarith [norm_nonneg (S x)]

end SixBirdsNeedles.XiCore
