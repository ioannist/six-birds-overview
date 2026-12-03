import SixBirdsNeedles.XiCore

/-! Variational currency on the actual range of a package, over real or complex Hilbert spaces.
The package may be singular or rectangular; no diagonal-energy surrogate is used. -/
noncomputable section
open scoped InnerProduct InnerProductSpace ENNReal
namespace SixBirdsNeedles.MainCore
open XiCore
variable {𝕜 E H F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [FiniteDimensional 𝕜 H]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
local instance Packaged_complete_E : CompleteSpace E := FiniteDimensional.complete 𝕜 E
local instance Packaged_complete_H : CompleteSpace H := FiniteDimensional.complete 𝕜 H
local instance Packaged_complete_F : CompleteSpace F := FiniteDimensional.complete 𝕜 F

/-- Pullback of the original energy along the declared package. -/
def packagedEnergy (C : E →L[𝕜] E) (Gamma : H →L[𝕜] E) : H →L[𝕜] H :=
  Gamma† ∘L C ∘L Gamma

/-- The native currency of the packaged problem. -/
def packagedCurrency (C : E →L[𝕜] E) (Gamma : H →L[𝕜] E) (L : E →L[𝕜] F) :
    F →L[𝕜] F := auditCurrency (packagedEnergy C Gamma) (L ∘L Gamma)

/-- A genuine variational supremum over admissible original-carrier vectors. -/
def rangeCapacity (C : E →L[𝕜] E) (Gamma : H →L[𝕜] E) (L : E →L[𝕜] F) (y : F) :
    ℝ≥0∞ := ⨆ u : {u : E // u ∈ Gamma.range ∧ auditCost C u ≤ 1},
      ENNReal.ofReal (‖inner 𝕜 y (L u)‖ ^ 2)

theorem packagedEnergy_positive (C : E →L[𝕜] E) (hC : C.IsPositive)
    (Gamma : H →L[𝕜] E) : (packagedEnergy C Gamma).IsPositive := hC.adjoint_conj Gamma

omit [FiniteDimensional 𝕜 F] in
/-- Parameterization of the package range preserves the entire feasible optimization problem. -/
theorem rangeCapacity_eq_packaged (C : E →L[𝕜] E) (Gamma : H →L[𝕜] E)
    (L : E →L[𝕜] F) (y : F) :
    rangeCapacity C Gamma L y = auditCapacity (packagedEnergy C Gamma) (L ∘L Gamma) y := by
  apply le_antisymm
  · apply iSup_le
    rintro ⟨u, ⟨x, hx⟩, hu⟩
    change Gamma x = u at hx
    have hc : auditCost (packagedEnergy C Gamma) x ≤ 1 := by
      rw [packagedEnergy, audit_cost_pullback, hx]
      exact hu
    exact le_iSup_of_le ⟨x, hc⟩ (by simp [hx])
  · apply iSup_le
    intro x
    have hc : auditCost C (Gamma x) ≤ 1 := by
      simpa only [packagedEnergy, audit_cost_pullback] using x.property
    exact le_iSup_of_le ⟨Gamma x, ⟨x, rfl⟩, hc⟩ le_rfl

/-- Full capacity formula, including singular packaged energy and redundant package coordinates. -/
theorem packaged_capacity (C : E →L[𝕜] E) (hC : C.IsPositive)
    (Gamma : H →L[𝕜] E) (L : E →L[𝕜] F)
    (hL : NullLegal (packagedEnergy C Gamma) (L ∘L Gamma)) (y : F) :
    rangeCapacity C Gamma L y = ENNReal.ofReal (RCLike.re ⟪y, packagedCurrency C Gamma L y⟫_𝕜) := by
  rw [rangeCapacity_eq_packaged]
  exact capacity_eq_currency _ (packagedEnergy_positive C hC Gamma) _ hL y

/-- The optimum has an actual representative in the original package range. -/
theorem packaged_capacity_attained (C : E →L[𝕜] E) (hC : C.IsPositive)
    (Gamma : H →L[𝕜] E) (L : E →L[𝕜] F)
    (hL : NullLegal (packagedEnergy C Gamma) (L ∘L Gamma)) (y : F) :
    ∃ u ∈ Gamma.range, auditCost C u ≤ 1 ∧
      ‖inner 𝕜 y (L u)‖ ^ 2 = RCLike.re ⟪y, packagedCurrency C Gamma L y⟫_𝕜 := by
  obtain ⟨x, hx, heq, _⟩ := capacity_attained _ (packagedEnergy_positive C hC Gamma) _ hL y
  exact ⟨Gamma x, ⟨x, rfl⟩, by simpa only [packagedEnergy, audit_cost_pullback] using hx, heq⟩

open Classical in
/-- Both branches of minimum spend, with the genuine inverse of the full response currency. -/
theorem packaged_minimum_spend (C : E →L[𝕜] E) (hC : C.IsPositive)
    (Gamma : H →L[𝕜] E) (L : E →L[𝕜] F)
    (hL : NullLegal (packagedEnergy C Gamma) (L ∘L Gamma)) (z : F) :
    minimumSpend (packagedEnergy C Gamma) (L ∘L Gamma) z =
      if z ∈ (L ∘L Gamma).range then
        ENNReal.ofReal (RCLike.re ⟪z, pinv (packagedCurrency C Gamma L) z⟫_𝕜) else ⊤ := by
  classical
  exact minimum_spend_duality_full _ (packagedEnergy_positive C hC Gamma) _ hL z

theorem packaged_currency_range (C : E →L[𝕜] E) (hC : C.IsPositive)
    (Gamma : H →L[𝕜] E) (L : E →L[𝕜] F)
    (hL : NullLegal (packagedEnergy C Gamma) (L ∘L Gamma)) :
    (packagedCurrency C Gamma L).range = (L ∘L Gamma).range :=
  audit_currency_range _ (packagedEnergy_positive C hC Gamma) _ hL

/-- Minimum cost in the original package range, rather than in package coordinates. -/
def rangeMinimumSpend (C : E →L[𝕜] E) (Gamma : H →L[𝕜] E)
    (L : E →L[𝕜] F) (z : F) : ℝ≥0∞ :=
  ⨅ u : {u : E // u ∈ Gamma.range ∧ L u = z}, ENNReal.ofReal (auditCost C u)

omit [FiniteDimensional 𝕜 F] in
/-- Reparameterization preserves the full infimum, including empty feasible sets. -/
theorem rangeMinimumSpend_eq_packaged (C : E →L[𝕜] E) (Gamma : H →L[𝕜] E)
    (L : E →L[𝕜] F) (z : F) :
    rangeMinimumSpend C Gamma L z = minimumSpend (packagedEnergy C Gamma) (L ∘L Gamma) z := by
  apply le_antisymm
  · apply le_iInf
    intro x
    apply iInf_le_of_le ⟨Gamma x, ⟨x, rfl⟩, x.property⟩
    simp only [packagedEnergy, audit_cost_pullback, le_refl]
  · apply le_iInf
    rintro ⟨u, ⟨x, hx⟩, hu⟩
    change Gamma x = u at hx
    apply iInf_le_of_le ⟨x, by simpa only [ContinuousLinearMap.comp_apply, hx] using hu⟩
    simp only [packagedEnergy, audit_cost_pullback, hx, le_refl]

open Classical in
/-- Both spend branches returned to vectors of the original carrier. -/
theorem range_minimum_spend (C : E →L[𝕜] E) (hC : C.IsPositive)
    (Gamma : H →L[𝕜] E) (L : E →L[𝕜] F)
    (hL : NullLegal (packagedEnergy C Gamma) (L ∘L Gamma)) (z : F) :
    rangeMinimumSpend C Gamma L z =
      if z ∈ (L ∘L Gamma).range then
        ENNReal.ofReal (RCLike.re ⟪z, pinv (packagedCurrency C Gamma L) z⟫_𝕜) else ⊤ := by
  rw [rangeMinimumSpend_eq_packaged]
  exact packaged_minimum_spend C hC Gamma L hL z

/-- A package coordinate realizes the exact minimum spend for every attainable response. -/
theorem range_minimum_spend_attained (C : E →L[𝕜] E) (hC : C.IsPositive)
    (Gamma : H →L[𝕜] E) (L : E →L[𝕜] F)
    (hL : NullLegal (packagedEnergy C Gamma) (L ∘L Gamma))
    {z : F} (hz : z ∈ (L ∘L Gamma).range) :
    ∃ a : H, L (Gamma a) = z ∧
      auditCost C (Gamma a) = RCLike.re ⟪z, pinv (packagedCurrency C Gamma L) z⟫_𝕜 := by
  obtain ⟨a, ha, hcost, _⟩ :=
    (energyFactor (packagedEnergy C Gamma) (packagedEnergy_positive C hC Gamma)).minimum_spend
      (L ∘L Gamma) hL hz
  refine ⟨a, ?_, ?_⟩
  · simpa only [ContinuousLinearMap.comp_apply] using ha
  · simpa only [packagedEnergy, audit_cost_pullback, packagedCurrency, auditCurrency] using hcost

omit [FiniteDimensional 𝕜 F] in
/-- The declared operator budget fails precisely when a response recombination witnesses excess. -/
theorem budget_failure_iff (K Theta : F →L[𝕜] F) :
    ¬ Loewner K Theta ↔ ∃ y, 0 < RCLike.re ⟪y, (K - Theta) y⟫_𝕜 := by
  simp only [Loewner, not_forall, not_le, ContinuousLinearMap.sub_apply,
    inner_sub_right, map_sub, sub_pos]

/-- Variational budget equivalence. Positivity of the declared budget prevents ENNReal clipping. -/
theorem packaged_budget_iff (C : E →L[𝕜] E) (hC : C.IsPositive)
    (Gamma : H →L[𝕜] E) (L : E →L[𝕜] F)
    (hL : NullLegal (packagedEnergy C Gamma) (L ∘L Gamma))
    (Theta : F →L[𝕜] F) (hTheta : Theta.IsPositive) :
    (∀ y, rangeCapacity C Gamma L y ≤ ENNReal.ofReal (RCLike.re ⟪y, Theta y⟫_𝕜)) ↔
      Loewner (packagedCurrency C Gamma L) Theta := by
  simp only [packaged_capacity C hC Gamma L hL, Loewner]
  exact forall_congr' fun y => ENNReal.ofReal_le_ofReal_iff (hTheta.re_inner_nonneg_right y)

end SixBirdsNeedles.MainCore
