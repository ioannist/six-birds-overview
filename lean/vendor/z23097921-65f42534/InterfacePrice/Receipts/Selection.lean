import InterfacePrice.Quote.Completeness

/-! # Explicit selection from a set-valued structural quote -/

universe u

namespace InterfacePrice

/-- A policy receipt selecting one member of a structural quote.  Selection is
additional data and is never inferred from the Pareto front itself. -/
structure QuoteSelectionReceipt
    (family : CandidateFamilyContract Package) where
  selectionPolicyId : String
  selected : StructuralInterfaceQuote family
  rejectedAlternativeIds : List String
  completenessStatus : Registry.CandidateCompletenessStatus
  completenessMatches : completenessStatus = family.completenessStatus
  policySourceReceiptId : String

namespace QuoteSelectionReceipt

/-- The chosen route is definitionally one of the family's Pareto-minimal
feasible candidates. -/
theorem selected_is_quote_member
    (receipt : QuoteSelectionReceipt family) :
    ParetoMinimalCandidate family receipt.selected.val :=
  receipt.selected.property

/-- Public candidate ID of the explicitly selected quote member. -/
def selectedCandidateId
    (receipt : QuoteSelectionReceipt family) : String :=
  receipt.selected.val.candidateId

end QuoteSelectionReceipt

/-- The selected structural route carries both the quote member and the policy
that selected it. -/
structure SelectedStructuralRoute
    (family : CandidateFamilyContract Package) where
  routeId : String
  currentCapabilityId : String
  selection : QuoteSelectionReceipt family

namespace SelectedStructuralRoute

/-- A selected route cannot be formed without an actual quote member. -/
theorem carries_pareto_minimal_candidate
    (route : SelectedStructuralRoute family) :
    ParetoMinimalCandidate family route.selection.selected.val :=
  route.selection.selected.property

end SelectedStructuralRoute

end InterfacePrice
