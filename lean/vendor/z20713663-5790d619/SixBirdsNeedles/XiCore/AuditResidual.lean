import SixBirdsNeedles.XiCore.Energy
import SixBirdsNeedles.XiCore.Bridges
import SixBirdsNeedles.XiCore.Extension
import SixBirdsNeedles.XiCore.Spectral
import SixBirdsNeedles.XiCore.DataProcessing

/-! Public original-energy contracts. All inverses are the constructed Moore–Penrose inverse. -/
noncomputable section
open scoped InnerProduct InnerProductSpace
namespace SixBirdsNeedles.XiCore
variable {𝕜 E F G H : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [FiniteDimensional 𝕜 G]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [FiniteDimensional 𝕜 H]
local instance AuditResidual_complete_E : CompleteSpace E := FiniteDimensional.complete 𝕜 E
local instance AuditResidual_complete_F : CompleteSpace F := FiniteDimensional.complete 𝕜 F
local instance AuditResidual_complete_G : CompleteSpace G := FiniteDimensional.complete 𝕜 G
local instance AuditResidual_complete_H : CompleteSpace H := FiniteDimensional.complete 𝕜 H

def auditCurrency (C : E →L[𝕜] E) (P : E →L[𝕜] F) : F →L[𝕜] F := P ∘L pinv C ∘L P†
def auditCross (C : E →L[𝕜] E) (D : E →L[𝕜] G) (L : E →L[𝕜] F) : F →L[𝕜] G :=
  D ∘L pinv C ∘L L†
def auditDecoder (C : E →L[𝕜] E) (D : E →L[𝕜] G) (L : E →L[𝕜] F) : F →L[𝕜] G :=
  auditCross C D L ∘L pinv (auditCurrency C L)
/-- Algebraic Schur expression. Its finite-spend interpretation requires null-legal probes. -/
def auditResidual (C : E →L[𝕜] E) (D : E →L[𝕜] G) (L : E →L[𝕜] F) : G →L[𝕜] G :=
  auditCurrency C D - auditDecoder C D L ∘L (auditCross C D L)†

namespace EnergyFactor
variable {C : E →L[𝕜] E} (Q : EnergyFactor C)

omit [FiniteDimensional 𝕜 G] in
theorem scaled_cross (D : E →L[𝕜] G) (L : E →L[𝕜] F) :
    Q.scaled D ∘L (Q.scaled L)† = auditCross C D L := by
  simp only [scaled, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_assoc]
  rw [← ContinuousLinearMap.comp_assoc Q.coordinates (Q.coordinates†), ← gram,
    coordinates_gram]
  rfl

omit [FiniteDimensional 𝕜 G] in
theorem scaled_decoder (D : E →L[𝕜] G) (L : E →L[𝕜] F) :
    decoder (Q.scaled D) (Q.scaled L) = auditDecoder C D L := by
  rw [decoder, ← ContinuousLinearMap.comp_assoc, scaled_cross, scaled_currency]
  rfl

theorem scaled_residual (D : E →L[𝕜] G) (L : E →L[𝕜] F) :
    xi (Q.scaled D) (Q.scaled L) = auditResidual C D L := by
  simp only [xi_schur, scaled_currency, scaled_cross, auditResidual, auditDecoder,
    auditCurrency, ContinuousLinearMap.comp_assoc]

omit [FiniteDimensional 𝕜 F] [FiniteDimensional 𝕜 G] in
theorem scaled_comp (A : F →L[𝕜] G) (L : E →L[𝕜] F) :
    Q.scaled (A ∘L L) = A ∘L Q.scaled L := ContinuousLinearMap.comp_assoc _ _ _

omit [FiniteDimensional 𝕜 F] in
theorem scaled_sub (P R : E →L[𝕜] F) : Q.scaled (P - R) = Q.scaled P - Q.scaled R :=
  ContinuousLinearMap.sub_comp _ _ _

omit [FiniteDimensional 𝕜 F] [FiniteDimensional 𝕜 G] in
/-- Equality of legal probes in energy coordinates returns to the actual original probes. -/
theorem scaled_factorization_iff (D : E →L[𝕜] G) (L : E →L[𝕜] F) (A : F →L[𝕜] G)
    (hD : NullLegal C D) (hL : NullLegal C L) :
    Q.scaled D = A ∘L Q.scaled L ↔ D = A ∘L L := by
  constructor
  · intro h
    ext x
    have hh := congrArg (fun T => T ((Q.synthesis†) x)) h
    simpa only [ContinuousLinearMap.comp_apply, Q.scaled_analysis D hD,
      Q.scaled_analysis L hL] using hh
  · intro h
    rw [h, Q.scaled_comp]

end EnergyFactor

/-- Original-energy projection identity and PSD, derived from positivity alone. -/
theorem audit_projection (C : E →L[𝕜] E) (hC : C.IsPositive)
    (D : E →L[𝕜] G) (L : E →L[𝕜] F) :
    auditResidual C D L = gram (residualMap ((energyFactor C hC).scaled D)
      ((energyFactor C hC).scaled L)) ∧ Loewner 0 (auditResidual C D L) := by
  rw [← (energyFactor C hC).scaled_residual D L]
  exact ⟨projection_identity _ _, xi_nonneg _ _⟩

/-- Exact conservation of target currency in the original positive audit:
decoded native currency plus the irreducible XI residual is the full
target currency. This identity supplies no bound on either term. -/
theorem audit_currency_decomposition (C : E →L[𝕜] E)
    (hC : C.IsPositive) (D : E →L[𝕜] G) (L : E →L[𝕜] F) :
    auditCurrency C D =
      auditDecoder C D L ∘L auditCurrency C L ∘L
        (auditDecoder C D L)† + auditResidual C D L := by
  let Q := energyFactor C hC
  have h := currency_decomposition (Q.scaled D) (Q.scaled L)
  simpa only [Q.scaled_currency, Q.scaled_decoder, Q.scaled_residual] using h


/-- Original-energy exact decoder identity, without elevated algebraic hypotheses. -/
theorem audit_optimal_residual (C : E →L[𝕜] E) (hC : C.IsPositive)
    (D : E →L[𝕜] G) (L : E →L[𝕜] F) (A : F →L[𝕜] G) :
    auditCurrency C (D - A ∘L L) = auditResidual C D L +
      (A - auditDecoder C D L) ∘L auditCurrency C L ∘L (A - auditDecoder C D L)† := by
  let Q := energyFactor C hC
  have h := optimal_residual_identity (Q.scaled D) (Q.scaled L) A
  rw [gram_comp, Q.scaled_decoder, Q.scaled_residual, Q.scaled_currency,
    ← Q.scaled_comp, ← Q.scaled_sub, Q.scaled_currency] at h
  exact h

/-- The complete exact-adequacy equivalence for the original null-legal probes. -/
theorem audit_exact_adequacy (C : E →L[𝕜] E) (hC : C.IsPositive)
    (D : E →L[𝕜] G) (L : E →L[𝕜] F) (hD : NullLegal C D) (hL : NullLegal C L) :
    (auditResidual C D L = 0 ↔ D = auditDecoder C D L ∘L L) ∧
    (D = auditDecoder C D L ∘L L ↔ ∃ A : F →L[𝕜] G, D = A ∘L L) ∧
    ((∃ A : F →L[𝕜] G, D = A ∘L L) ↔ L.ker ≤ D.ker) := by
  let Q := energyFactor C hC
  have h := exact_adequacy (Q.scaled D) (Q.scaled L)
  rw [Q.scaled_residual, Q.scaled_decoder] at h
  simp only [Q.scaled_factorization_iff D L _ hD hL] at h
  refine ⟨h.1, h.2.1, ⟨?_, ?_⟩⟩
  · rintro ⟨A, ha⟩ x hx
    change D x = 0
    rw [ha, ContinuousLinearMap.comp_apply]
    change L x = 0 at hx
    simp [hx]
  · intro hk
    apply h.2.2.mpr
    intro w hw
    exact hk hw

/-- Original-energy native and residual budgets compose without a supplied Schur identity. -/
theorem audit_promotion (C : E →L[𝕜] E) (hC : C.IsPositive)
    (D : E →L[𝕜] G) (L : E →L[𝕜] F) (Theta : F →L[𝕜] F) (Omega : G →L[𝕜] G)
    (hL : Loewner (auditCurrency C L) Theta) (hXi : Loewner (auditResidual C D L) Omega) :
    Loewner (auditCurrency C D)
      (auditDecoder C D L ∘L Theta ∘L (auditDecoder C D L)† + Omega) := by
  let Q := energyFactor C hC
  have h := adequacy_promotion (Q.scaled D) (Q.scaled L) Theta Omega
  simp only [Q.scaled_currency, Q.scaled_residual, Q.scaled_decoder] at h
  exact h hL hXi

/-- The original probe range is exactly the currency range for null-legal probes. -/
theorem audit_currency_range (C : E →L[𝕜] E) (hC : C.IsPositive)
    (P : E →L[𝕜] F) (hP : NullLegal C P) : (auditCurrency C P).range = P.range := by
  rw [auditCurrency, ← (energyFactor C hC).scaled_currency, range_gram,
    (energyFactor C hC).scaled_range P hP]

/-- Original-energy Loewner minimality for every candidate explanation map. -/
theorem audit_optimality (C : E →L[𝕜] E) (hC : C.IsPositive)
    (D : E →L[𝕜] G) (L : E →L[𝕜] F) (A : F →L[𝕜] G) :
    Loewner (auditResidual C D L) (auditCurrency C (D - A ∘L L)) := by
  let Q := energyFactor C hC
  have h := optimal_residual_le (Q.scaled D) (Q.scaled L) A
  rw [Q.scaled_residual, ← Q.scaled_comp, ← Q.scaled_sub, Q.scaled_currency] at h
  exact h

end SixBirdsNeedles.XiCore

namespace SixBirdsNeedles.XiCore

variable {E₀ F₀ G₀ : Type*}
  [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [NormedAddCommGroup F₀] [InnerProductSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [NormedAddCommGroup G₀] [InnerProductSpace ℝ G₀] [FiniteDimensional ℝ G₀]
local instance : CompleteSpace E₀ := FiniteDimensional.complete ℝ E₀
local instance : CompleteSpace F₀ := FiniteDimensional.complete ℝ F₀
local instance : CompleteSpace G₀ := FiniteDimensional.complete ℝ G₀

/-- On one realized response, a subunit XI residual fraction can be absorbed
into the complete original-energy target currency. The native payment is a
separate numeric input; an application must derive it from its actual probe. -/
theorem realized_audit_xi_absorption_real
    (C : E₀ →L[ℝ] E₀) (hC : C.IsPositive)
    (D : E₀ →L[ℝ] G₀) (L : E₀ →L[ℝ] F₀) (z : G₀)
    (K q : ℝ) (hq : q < 1)
    (hnative : inner ℝ z
      ((auditDecoder C D L ∘L auditCurrency C L ∘L
        (auditDecoder C D L)†) z) ≤ K)
    (hresidual : inner ℝ z ((auditResidual C D L) z) ≤
      q * inner ℝ z ((auditCurrency C D) z)) :
    inner ℝ z ((auditCurrency C D) z) ≤ K / (1 - q) := by
  have hsplit : inner ℝ z ((auditCurrency C D) z) =
      inner ℝ z ((auditDecoder C D L ∘L auditCurrency C L ∘L
        (auditDecoder C D L)†) z) +
      inner ℝ z ((auditResidual C D L) z) := by
    rw [audit_currency_decomposition C hC D L]
    simp only [ContinuousLinearMap.add_apply, inner_add_right]
  apply (le_div_iff₀ (sub_pos.mpr hq)).mpr
  nlinarith

/-- Operator form of the same absorption law. The decoded native channel
includes the XI transport decoder, so its bound cannot be replaced by a
bound on the raw native currency alone. -/
theorem audit_xi_operator_absorption_real
    (C : E₀ →L[ℝ] E₀) (hC : C.IsPositive)
    (D : E₀ →L[ℝ] G₀) (L : E₀ →L[ℝ] F₀)
    (K q : ℝ) (hq : q < 1)
    (hnative : Loewner
      (auditDecoder C D L ∘L auditCurrency C L ∘L
        (auditDecoder C D L)†)
      (K • ContinuousLinearMap.id ℝ G₀))
    (hresidual : Loewner (auditResidual C D L)
      (q • auditCurrency C D)) :
    Loewner (auditCurrency C D)
      ((K / (1 - q)) • ContinuousLinearMap.id ℝ G₀) := by
  intro z
  have hn := hnative z
  have hr := hresidual z
  have hb := realized_audit_xi_absorption_real C hC D L z
    (K * ‖z‖ ^ 2) q hq (by simpa [real_inner_smul_right] using hn)
    (by simpa [real_inner_smul_right] using hr)
  have heq : (K * ‖z‖ ^ 2) / (1 - q) = (K / (1 - q)) * ‖z‖ ^ 2 := by ring
  rw [heq] at hb
  simpa [real_inner_smul_right] using hb

end SixBirdsNeedles.XiCore
