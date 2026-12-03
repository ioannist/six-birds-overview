import SixBirdsNeedles.XiCore.AuditResidual

/-! General finite-dimensional return from an original audit to an actual target.
The operator currency, the audit cost of the realized input, the route, and
the reconstruction error are distinct quantities. None is supplied by an
AOR acceptance certificate alone. -/

noncomputable section
open scoped InnerProduct InnerProductSpace
namespace SixBirdsNeedles.XiCore

variable {𝕜 E F G Z : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [FiniteDimensional 𝕜 G]
  [NormedAddCommGroup Z] [InnerProductSpace 𝕜 Z] [FiniteDimensional 𝕜 Z]
local instance actualReadout_complete_E : CompleteSpace E := FiniteDimensional.complete 𝕜 E
local instance actualReadout_complete_F : CompleteSpace F := FiniteDimensional.complete 𝕜 F
local instance actualReadout_complete_G : CompleteSpace G := FiniteDimensional.complete 𝕜 G
local instance actualReadout_complete_Z : CompleteSpace Z := FiniteDimensional.complete 𝕜 Z

/-- Currency bounds the realized pairing only after multiplication by its
actual audit energy. Singular audits are allowed when the target is null-legal. -/
theorem actual_pairing_sq_le (C : E →L[𝕜] E) (hC : C.IsPositive)
    (D : E →L[𝕜] G) (hD : NullLegal C D) (u : E) (z : G) :
    ‖inner 𝕜 z (D u)‖ ^ 2 ≤
      RCLike.re ⟪z, auditCurrency C D z⟫_𝕜 * auditCost C u := by
  let Q := energyFactor C hC
  have hi : inner 𝕜 z (D u) = inner 𝕜 (((Q.scaled D)†) z) ((Q.synthesis†) u) := by
    rw [ContinuousLinearMap.adjoint_inner_left, Q.scaled_analysis D hD]
  have hk : RCLike.re ⟪z, auditCurrency C D z⟫_𝕜 = ‖((Q.scaled D)†) z‖ ^ 2 := by
    rw [auditCurrency, ← Q.scaled_currency, gram_quadratic]
  rw [hi, hk, Q.cost_eq_norm]
  simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _)
    (norm_inner_le_norm (𝕜 := 𝕜) (((Q.scaled D)†) z) ((Q.synthesis†) u)) 2

/-- A uniform operator-currency cap bounds the realized target response. -/
theorem actual_response_sq_le (C : E →L[𝕜] E) (hC : C.IsPositive)
    (D : E →L[𝕜] G) (hD : NullLegal C D) (B : ℝ) (hBnonneg : 0 ≤ B)
    (hB : ∀ z, RCLike.re ⟪z, auditCurrency C D z⟫_𝕜 ≤ B * ‖z‖ ^ 2)
    (u : E) : ‖D u‖ ^ 2 ≤ B * auditCost C u := by
  have hc : 0 ≤ auditCost C u := hC.re_inner_nonneg_right u
  have h := (actual_pairing_sq_le C hC D hD u (D u)).trans
    (mul_le_mul_of_nonneg_right (hB (D u)) hc)
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm] at h
  by_cases hz : ‖D u‖ ^ 2 = 0
  · rw [hz]
    exact mul_nonneg hBnonneg hc
  · have hpos : 0 < ‖D u‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hz)
    nlinarith

/-- Separate native and residual quadratic caps yield an explicit routed cap.
The decoder and route gains appear as adjoint operator norms (equal to their
ordinary operator norms), so neither amplification is hidden in `B`. -/
theorem routed_promoted_operator_cap
    (A : F →L[𝕜] G) (S : G →L[𝕜] Z)
    (Theta : F →L[𝕜] F) (Omega : G →L[𝕜] G)
    (nativeCap residualCap : ℝ)
    (hnativeNonneg : 0 ≤ nativeCap) (hresidualNonneg : 0 ≤ residualCap)
    (hnative : ∀ y, RCLike.re ⟪y, Theta y⟫_𝕜 ≤ nativeCap * ‖y‖ ^ 2)
    (hresidual : ∀ y, RCLike.re ⟪y, Omega y⟫_𝕜 ≤ residualCap * ‖y‖ ^ 2) :
    ∀ z, RCLike.re ⟪z, (S ∘L (A ∘L Theta ∘L A† + Omega) ∘L S†) z⟫_𝕜 ≤
      (‖S†‖ ^ 2 * (‖A†‖ ^ 2 * nativeCap + residualCap)) * ‖z‖ ^ 2 := by
  intro z
  let y := (S†) z
  have heq : RCLike.re ⟪z, (S ∘L (A ∘L Theta ∘L A† + Omega) ∘L S†) z⟫_𝕜 =
      RCLike.re ⟪(A†) y, Theta ((A†) y)⟫_𝕜 + RCLike.re ⟪y, Omega y⟫_𝕜 := by
    dsimp [y]
    simp only [← S.adjoint_inner_left, inner_add_right, ← A.adjoint_inner_left]
    simp
  rw [heq]
  have hA := (A†).le_opNorm y
  have hS := (S†).le_opNorm z
  have hAsq : ‖(A†) y‖ ^ 2 ≤ ‖A†‖ ^ 2 * ‖y‖ ^ 2 := by
    convert pow_le_pow_left₀ (norm_nonneg _) hA 2 using 1; ring
  have hSsq : ‖y‖ ^ 2 ≤ ‖S†‖ ^ 2 * ‖z‖ ^ 2 := by
    dsimp [y]
    convert pow_le_pow_left₀ (norm_nonneg _) hS 2 using 1; ring
  have hAterm := (hnative ((A†) y)).trans
    (mul_le_mul_of_nonneg_left hAsq hnativeNonneg)
  have hOterm := hresidual y
  have hK : 0 ≤ ‖A†‖ ^ 2 * nativeCap + residualCap := by
    positivity
  have hsum : RCLike.re ⟪(A†) y, Theta ((A†) y)⟫_𝕜 +
      RCLike.re ⟪y, Omega y⟫_𝕜 ≤
      (‖A†‖ ^ 2 * nativeCap + residualCap) * ‖y‖ ^ 2 := by
    nlinarith
  exact hsum.trans (by
    have h := mul_le_mul_of_nonneg_left hSsq hK
    nlinarith)

/-- Native prediction and Xi adequacy residual promote to a routed response
bound. `B` bounds the displayed *routed* promoted operator, so amplification
cannot be discarded. The audit factor belongs to the actual input `u`. -/
theorem promoted_routed_response_sq_le (C : E →L[𝕜] E) (hC : C.IsPositive)
    (D : E →L[𝕜] G) (L : E →L[𝕜] F) (hD : NullLegal C D)
    (S : G →L[𝕜] Z) (Theta : F →L[𝕜] F) (Omega : G →L[𝕜] G)
    (B : ℝ) (hB : 0 ≤ B)
    (hL : Loewner (auditCurrency C L) Theta)
    (hXi : Loewner (auditResidual C D L) Omega)
    (htotal : ∀ z, RCLike.re ⟪z,
      (S ∘L (auditDecoder C D L ∘L Theta ∘L (auditDecoder C D L)† + Omega) ∘L S†) z⟫_𝕜
      ≤ B * ‖z‖ ^ 2) (u : E) :
    ‖S (D u)‖ ^ 2 ≤ B * auditCost C u := by
  apply actual_response_sq_le C hC (S ∘L D) ?_ B hB ?_ u
  · intro x hx
    change S (D x) = 0
    rw [show D x = 0 from hD hx, map_zero]
  · intro z
    have hb := loewner_congr (audit_promotion C hC D L Theta Omega hL hXi) S z
    have heq : auditCurrency C (S ∘L D) = S ∘L auditCurrency C D ∘L S† := by
      simp only [auditCurrency, ContinuousLinearMap.adjoint_comp,
        ContinuousLinearMap.comp_assoc]
    rw [heq]
    exact hb.trans (htotal z)

omit [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 G] [FiniteDimensional 𝕜 Z] in
/-- A target recovered through a routed response pays the operator norm of
the reconstruction map and the squared error of an approximate return. -/
theorem approximate_original_sq_le (D Q : E →L[𝕜] G) (S : G →L[𝕜] Z)
    (R : Z →L[𝕜] G) (hR : D = R ∘L S ∘L D + Q)
    (u : E) (budget error : ℝ)
    (hbudget : ‖S (D u)‖ ^ 2 ≤ budget) (herror : ‖Q u‖ ^ 2 ≤ error) :
    ‖D u‖ ^ 2 ≤ 2 * (‖R‖ ^ 2 * budget + error) := by
  have hr : D u = R (S (D u)) + Q u := DFunLike.congr_fun hR u
  have hnorm := pow_le_pow_left₀ (norm_nonneg _)
    (R.le_opNorm (S (D u))) 2
  rw [mul_pow] at hnorm
  have hb := hnorm.trans (mul_le_mul_of_nonneg_left hbudget (sq_nonneg ‖R‖))
  have hadd := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (R (S (D u))) (Q u)) 2
  rw [hr]
  nlinarith [sq_nonneg (‖R (S (D u))‖ - ‖Q u‖)]

/-- The complete finite-dimensional readout chain: native prediction and
adequacy residual, actual audit amplitude, route amplification,
reconstruction norm, and reconstruction defect remain explicit. -/
theorem promoted_original_sq_le (C : E →L[𝕜] E) (hC : C.IsPositive)
    (D Q : E →L[𝕜] G) (L : E →L[𝕜] F) (hD : NullLegal C D)
    (S : G →L[𝕜] Z) (R : Z →L[𝕜] G)
    (Theta : F →L[𝕜] F) (Omega : G →L[𝕜] G)
    (B : ℝ) (hB : 0 ≤ B)
    (hL : Loewner (auditCurrency C L) Theta)
    (hXi : Loewner (auditResidual C D L) Omega)
    (htotal : ∀ z, RCLike.re ⟪z,
      (S ∘L (auditDecoder C D L ∘L Theta ∘L (auditDecoder C D L)† + Omega) ∘L S†) z⟫_𝕜
      ≤ B * ‖z‖ ^ 2)
    (hR : D = R ∘L S ∘L D + Q)
    (u : E) (error : ℝ) (herror : ‖Q u‖ ^ 2 ≤ error) :
    ‖D u‖ ^ 2 ≤ 2 * (‖R‖ ^ 2 * (B * auditCost C u) + error) := by
  exact approximate_original_sq_le D Q S R hR u (B * auditCost C u) error
    (promoted_routed_response_sq_le C hC D L hD S Theta Omega B hB hL hXi htotal u)
    herror

omit [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 G] [FiniteDimensional 𝕜 Z] in
/-- A distinct original target may include a reconstruction defect and a
source-admission defect. Both are charged on the realized input, while the
routed intermediate response has its own budget. -/
theorem routed_target_with_source_sq_le
    (D T Q J : E →L[𝕜] G) (S : G →L[𝕜] Z) (R : Z →L[𝕜] G)
    (hT : T = R ∘L S ∘L D + Q + J) (u : E)
    (budget reconstructionError sourceCost : ℝ)
    (hbudget : ‖S (D u)‖ ^ 2 ≤ budget)
    (hreconstruction : ‖Q u‖ ^ 2 ≤ reconstructionError)
    (hsource : ‖J u‖ ^ 2 ≤ sourceCost) :
    ‖T u‖ ^ 2 ≤
      3 * (‖R‖ ^ 2 * budget + reconstructionError + sourceCost) := by
  have ht : T u = R (S (D u)) + Q u + J u := DFunLike.congr_fun hT u
  have hr := pow_le_pow_left₀ (norm_nonneg _)
    (R.le_opNorm (S (D u))) 2
  rw [mul_pow] at hr
  have hroute := hr.trans
    (mul_le_mul_of_nonneg_left hbudget (sq_nonneg ‖R‖))
  have hn : ‖T u‖ ≤ ‖R (S (D u))‖ + ‖Q u‖ + ‖J u‖ := by
    rw [ht]
    calc
      ‖R (S (D u)) + Q u + J u‖ ≤ ‖R (S (D u)) + Q u‖ + ‖J u‖ :=
        norm_add_le _ _
      _ ≤ (‖R (S (D u))‖ + ‖Q u‖) + ‖J u‖ := by
        have h := norm_add_le (R (S (D u))) (Q u)
        linarith
  have hs := pow_le_pow_left₀ (norm_nonneg _) hn 2
  nlinarith [sq_nonneg (‖R (S (D u))‖ - ‖Q u‖),
    sq_nonneg (‖R (S (D u))‖ - ‖J u‖),
    sq_nonneg (‖Q u‖ - ‖J u‖)]

/-- Full general Xi-to-original-target return with the source and
reconstruction costs kept separate from native and adequacy currency. -/
theorem promoted_original_with_source_sq_le
    (C : E →L[𝕜] E) (hC : C.IsPositive)
    (D T Q J : E →L[𝕜] G) (L : E →L[𝕜] F) (hD : NullLegal C D)
    (S : G →L[𝕜] Z) (R : Z →L[𝕜] G)
    (Theta : F →L[𝕜] F) (Omega : G →L[𝕜] G)
    (B : ℝ) (hB : 0 ≤ B)
    (hL : Loewner (auditCurrency C L) Theta)
    (hXi : Loewner (auditResidual C D L) Omega)
    (htotal : ∀ z, RCLike.re ⟪z,
      (S ∘L (auditDecoder C D L ∘L Theta ∘L (auditDecoder C D L)† + Omega) ∘L S†) z⟫_𝕜
      ≤ B * ‖z‖ ^ 2)
    (hT : T = R ∘L S ∘L D + Q + J)
    (u : E) (reconstructionError sourceCost : ℝ)
    (hreconstruction : ‖Q u‖ ^ 2 ≤ reconstructionError)
    (hsource : ‖J u‖ ^ 2 ≤ sourceCost) :
    ‖T u‖ ^ 2 ≤
      3 * (‖R‖ ^ 2 * (B * auditCost C u) + reconstructionError + sourceCost) := by
  exact routed_target_with_source_sq_le D T Q J S R hT u
    (B * auditCost C u) reconstructionError sourceCost
    (promoted_routed_response_sq_le C hC D L hD S Theta Omega B hB hL hXi htotal u)
    hreconstruction hsource

/-- The explicit scalar form of the whole chain. The native and adequacy
caps are separate, and the decoder/route amplification is displayed in the
result rather than assumed as one opaque routed cap. -/
theorem promoted_original_with_scalar_caps
    (C : E →L[𝕜] E) (hC : C.IsPositive)
    (D T Q J : E →L[𝕜] G) (L : E →L[𝕜] F) (hD : NullLegal C D)
    (S : G →L[𝕜] Z) (R : Z →L[𝕜] G)
    (Theta : F →L[𝕜] F) (Omega : G →L[𝕜] G)
    (nativeCap residualCap : ℝ)
    (hnativeNonneg : 0 ≤ nativeCap) (hresidualNonneg : 0 ≤ residualCap)
    (hL : Loewner (auditCurrency C L) Theta)
    (hXi : Loewner (auditResidual C D L) Omega)
    (hnative : ∀ y, RCLike.re ⟪y, Theta y⟫_𝕜 ≤ nativeCap * ‖y‖ ^ 2)
    (hresidual : ∀ y, RCLike.re ⟪y, Omega y⟫_𝕜 ≤ residualCap * ‖y‖ ^ 2)
    (hT : T = R ∘L S ∘L D + Q + J)
    (u : E) (reconstructionError sourceCost : ℝ)
    (hreconstruction : ‖Q u‖ ^ 2 ≤ reconstructionError)
    (hsource : ‖J u‖ ^ 2 ≤ sourceCost) :
    ‖T u‖ ^ 2 ≤ 3 * (‖R‖ ^ 2 *
      ((‖S†‖ ^ 2 * (‖(auditDecoder C D L)†‖ ^ 2 * nativeCap + residualCap)) *
        auditCost C u) + reconstructionError + sourceCost) := by
  let B := ‖S†‖ ^ 2 * (‖(auditDecoder C D L)†‖ ^ 2 * nativeCap + residualCap)
  have hB : 0 ≤ B := by
    dsimp [B]
    positivity
  have htotal := routed_promoted_operator_cap (auditDecoder C D L) S Theta Omega
    nativeCap residualCap hnativeNonneg hresidualNonneg hnative hresidual
  exact promoted_original_with_source_sq_le C hC D T Q J L hD S R Theta Omega
    B hB hL hXi htotal hT u reconstructionError sourceCost hreconstruction hsource

end SixBirdsNeedles.XiCore
