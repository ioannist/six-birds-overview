import InterfacePrice.Calibration
import InterfacePrice.Quote.Pareto

/-!
# InterfacePrice.ShadowPrice

A shadow price is a finite difference of one explicitly declared value/budget
policy.  It is not a structural interface quote and it is not a historical
purchase price.
-/

namespace InterfacePrice

/-- A finite-budget value policy attached to one already-defined structural
quote.  Values are integer-valued in the Mathlib-free finite core. -/
structure FiniteBudgetValuePolicy where
  policyId : String
  structuralQuoteId : String
  budgetAxis : InterfaceCostAxis
  maximumBudget : Nat
  value : Nat → Int
  sourceReceiptId : String

namespace FiniteBudgetValuePolicy

/-- Adjacent monotonicity on the declared finite budget interval. -/
def ValueNondecreasing (policy : FiniteBudgetValuePolicy) : Prop :=
  ∀ b, b < policy.maximumBudget →
    policy.value b ≤ policy.value (b + 1)

/-- Nonnegative value on the declared finite budget interval. -/
def ValueNonnegative (policy : FiniteBudgetValuePolicy) : Prop :=
  ∀ b, b ≤ policy.maximumBudget → 0 ≤ policy.value b

/-- The policy is constant from `stage` onward.  Values after the declared
maximum are included because the public shadow-price function is total. -/
def SaturatesFrom (policy : FiniteBudgetValuePolicy) (stage : Nat) : Prop :=
  stage ≤ policy.maximumBudget ∧
    ∀ b, stage ≤ b → policy.value b = policy.value stage

/-- Diminishing returns is an additional hypothesis on shadow increments. -/
def DiminishingReturns (policy : FiniteBudgetValuePolicy) : Prop :=
  ∀ b, b + 1 < policy.maximumBudget →
    (policy.value (b + 2) - policy.value (b + 1)) ≤
      (policy.value (b + 1) - policy.value b)

end FiniteBudgetValuePolicy

/-- The dual marginal value of one further unit of the declared budget. -/
def InterfaceShadowPrice
    (policy : FiniteBudgetValuePolicy) (budget : Nat) : Int :=
  policy.value (budget + 1) - policy.value budget

/-- Sum of `count` adjacent shadow increments beginning at `start`. -/
def ShadowPriceSum
    (policy : FiniteBudgetValuePolicy) (start : Nat) : Nat → Int
  | 0 => 0
  | count + 1 =>
      ShadowPriceSum policy start count +
        InterfaceShadowPrice policy (start + count)

/-- Adjacent value monotonicity makes every in-range shadow increment
nonnegative. -/
theorem shadowPrice_nonnegative_of_value_nondecreasing
    (policy : FiniteBudgetValuePolicy)
    (hMonotone : policy.ValueNondecreasing)
    {budget : Nat} (hBudget : budget < policy.maximumBudget) :
    0 ≤ InterfaceShadowPrice policy budget := by
  unfold InterfaceShadowPrice
  have h := hMonotone budget hBudget
  omega

/-- Finite differences telescope exactly. -/
theorem shadowPriceSum_telescopes
    (policy : FiniteBudgetValuePolicy) (start count : Nat) :
    ShadowPriceSum policy start count =
      policy.value (start + count) - policy.value start := by
  induction count with
  | zero => simp [ShadowPriceSum]
  | succ count ih =>
      rw [ShadowPriceSum, ih]
      unfold InterfaceShadowPrice
      have hIndex : start + count + 1 = start + (count + 1) := by omega
      rw [hIndex]
      omega

/-- After saturation, every further shadow increment is exactly zero. -/
theorem shadowPrice_zero_after_saturation
    (policy : FiniteBudgetValuePolicy) {stage budget : Nat}
    (hSaturation : policy.SaturatesFrom stage)
    (hStage : stage ≤ budget) :
    InterfaceShadowPrice policy budget = 0 := by
  unfold InterfaceShadowPrice
  have hHere : policy.value budget = policy.value stage :=
    hSaturation.2 budget hStage
  have hNext : policy.value (budget + 1) = policy.value stage :=
    hSaturation.2 (budget + 1) (Nat.le_trans hStage (Nat.le_add_right budget 1))
  rw [hHere, hNext]
  omega

/-- Discrete concavity/diminishing returns is precisely the additional gate
needed for a monotone-shadow conclusion. -/
theorem shadowPrice_nonincreasing_of_diminishingReturns
    (policy : FiniteBudgetValuePolicy)
    (hDiminishing : policy.DiminishingReturns)
    {budget : Nat} (hBudget : budget + 1 < policy.maximumBudget) :
    InterfaceShadowPrice policy (budget + 1) ≤
      InterfaceShadowPrice policy budget := by
  exact hDiminishing budget hBudget

/-- A proof-bearing finite shadow-price package. -/
structure ShadowPriceCertificate (policy : FiniteBudgetValuePolicy) where
  valueNonnegative : policy.ValueNonnegative
  valueNondecreasing : policy.ValueNondecreasing
  saturationStage : Nat
  saturation : policy.SaturatesFrom saturationStage

/-- The positive finite calculus behind IP-T10. -/
structure ShadowPriceConclusion
    (policy : FiniteBudgetValuePolicy)
    (certificate : ShadowPriceCertificate policy) : Prop where
  nonnegativeInRange :
    ∀ budget, budget < policy.maximumBudget →
      0 ≤ InterfaceShadowPrice policy budget
  telescoping :
    ∀ start count,
      ShadowPriceSum policy start count =
        policy.value (start + count) - policy.value start
  zeroAfterSaturation :
    ∀ budget, certificate.saturationStage ≤ budget →
      InterfaceShadowPrice policy budget = 0

/-- IP-T10A — monotonic value, nonnegative marginal value, telescoping, and
finite saturation. -/
theorem IP_T10A_finite_shadow_price_calculus
    (policy : FiniteBudgetValuePolicy)
    (certificate : ShadowPriceCertificate policy) :
    ShadowPriceConclusion policy certificate := by
  refine {
    nonnegativeInRange := ?_
    telescoping := ?_
    zeroAfterSaturation := ?_ }
  · intro budget hBudget
    exact shadowPrice_nonnegative_of_value_nondecreasing
      policy certificate.valueNondecreasing hBudget
  · intro start count
    exact shadowPriceSum_telescopes policy start count
  · intro budget hBudget
    exact shadowPrice_zero_after_saturation
      policy certificate.saturation hBudget

/-- A bundle used to prove that the structural quote does not determine a
policy-dependent shadow price. -/
structure QuoteShadowPolicyBundle where
  quote : StructuralQuoteView
  policy : FiniteBudgetValuePolicy

/-- Equal structural quote data with distinct shadow increments refutes every
quote-only decoder of shadow price. -/
theorem structuralQuote_does_not_determine_shadowPrice_of_collision
    (left right : QuoteShadowPolicyBundle) (budget : Nat)
    (hQuote : left.quote = right.quote)
    (hShadow : InterfaceShadowPrice left.policy budget ≠
      InterfaceShadowPrice right.policy budget) :
    ¬ DeterminedBy QuoteShadowPolicyBundle.quote
        (fun item => InterfaceShadowPrice item.policy budget) :=
  not_determinedBy_of_collision
    QuoteShadowPolicyBundle.quote
    (fun item => InterfaceShadowPrice item.policy budget)
    left right hQuote hShadow

/-- The finite structural theorem family for shadow price. -/
theorem IP_T10_interface_shadow_price_under_explicit_value_budget_policy
    (policy : FiniteBudgetValuePolicy)
    (certificate : ShadowPriceCertificate policy) :
    ShadowPriceConclusion policy certificate :=
  IP_T10A_finite_shadow_price_calculus policy certificate

end InterfacePrice
