import ResourceAccessibility.Language.Contracts
import ResourceAccessibility.Verification.Contracts

namespace ResourceAccessibility.Accessibility

open ResourceAccessibility.Verification

/-- A complete finite accessibility claim.  The semantic current view is only
one projection; language, budget, verification, realization, oracle, source,
and history remain separately carried. -/
structure AccessibilityClaim where
  claimId : String
  problemId : String
  currentResultId : String
  outcome : AccessibilityOutcome
  languageId : String
  budgetId : String
  verificationTarget : VerificationTarget
  completenessStatus : CompletenessStatus
  realizationId : String
  oracleId : String
  sourceIds : List String
  history : List String
  deriving Repr, DecidableEq, BEq

structure CurrentAccessibilityView where
  problemId : String
  currentResultId : String
  semanticStatus : AccessFailureKind
  deriving Repr, DecidableEq, BEq

def currentView (c : AccessibilityClaim) : CurrentAccessibilityView where
  problemId := c.problemId
  currentResultId := c.currentResultId
  semanticStatus := c.outcome.semantic

/-- A field is reconstructible from a view when one decoder works for every record. -/
def FieldFactorsThrough {A V H : Type} (view : A → V) (field : A → H) : Prop :=
  ∃ decode : V → H, ∀ a, decode (view a) = field a

theorem not_fieldFactorsThrough_of_collision {A V H : Type}
    (view : A → V) (field : A → H) {a b : A}
    (hview : view a = view b) (hfield : field a ≠ field b) :
    ¬ FieldFactorsThrough view field := by
  rintro ⟨decode, hdecode⟩
  apply hfield
  calc
    field a = decode (view a) := (hdecode a).symm
    _ = decode (view b) := congrArg decode hview
    _ = field b := hdecode b

end ResourceAccessibility.Accessibility
