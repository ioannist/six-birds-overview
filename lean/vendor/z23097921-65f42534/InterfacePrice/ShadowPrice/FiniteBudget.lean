import InterfacePrice.ShadowPrice

/-! # Finite-budget shadow-price policy receipts -/

namespace InterfacePrice

/-- Explicit record of the hypotheses used when interpreting finite
differences as interface shadow prices. -/
structure ShadowPricePolicyReceipt
    (policy : FiniteBudgetValuePolicy) where
  goalId : String
  familyId : String
  scalarizationPolicyId : String
  feasibilityRelationId : String
  valueInterpretation : String
  certificate : ShadowPriceCertificate policy
  nonclaims : List String
  sourceReceiptId : String

namespace ShadowPricePolicyReceipt

/-- A shadow-price receipt is usable only when the principal semantic fields
are named. -/
def WellFormed
    (receipt : ShadowPricePolicyReceipt policy) : Prop :=
  receipt.goalId ≠ "" ∧
  receipt.familyId ≠ "" ∧
  receipt.scalarizationPolicyId ≠ "" ∧
  receipt.feasibilityRelationId ≠ "" ∧
  receipt.valueInterpretation ≠ "" ∧
  receipt.sourceReceiptId ≠ ""

end ShadowPricePolicyReceipt

/-- A same-increment collision does not reconstruct the Pareto front that was
valued. -/
structure ShadowFrontView where
  policyId : String
  budget : Nat
  shadowIncrement : Int
  frontCandidateIds : List String
  deriving Repr, DecidableEq

/-- A shadow increment alone cannot recover two different structural fronts. -/
theorem shadowIncrement_does_not_determine_structuralFront_of_collision
    (left right : ShadowFrontView)
    (hShadow :
      (left.budget, left.shadowIncrement) =
        (right.budget, right.shadowIncrement))
    (hFront : left.frontCandidateIds ≠ right.frontCandidateIds) :
    ¬ DeterminedBy
        (fun item : ShadowFrontView => (item.budget, item.shadowIncrement))
        ShadowFrontView.frontCandidateIds :=
  not_determinedBy_of_collision
    (fun item : ShadowFrontView => (item.budget, item.shadowIncrement))
    ShadowFrontView.frontCandidateIds left right hShadow hFront

end InterfacePrice
