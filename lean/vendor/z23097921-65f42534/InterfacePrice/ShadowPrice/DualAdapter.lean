import InterfacePrice.ShadowPrice.FiniteBudget
import SixBirdsFoundationsV.Laws.E8ControlPrice

/-!
# Dual-interpretation boundary

The finite difference `InterfaceShadowPrice` receives a KKT/control-price
interpretation only through a separately supplied theorem whose hypotheses are
carried explicitly.  The imported Foundations-V theorem remains the owner of
its component-shadow-price result.
-/

namespace InterfacePrice

/-- Minimal exact gate shared by the finite adapter and the imported E8
component theorem.  The propositions are kept generic so the adapter does not
pretend to rebuild the large domain-specific E8 package. -/
structure ControlPriceDualGate
    (Binding Identified NoSlackViolation NoProxyFailure : Prop) : Prop where
  binding : Binding
  identified : Identified
  noSlackViolation : NoSlackViolation
  noProxyFailure : NoProxyFailure

/-- Additional optimization hypotheses required before a multiplier/KKT
interpretation is licensed. -/
structure KKTShadowPriceGate
    (Feasible Concave ConstraintQualified PrimalOptimal DualOptimal : Prop) : Prop where
  feasible : Feasible
  concave : Concave
  constraintQualified : ConstraintQualified
  primalOptimal : PrimalOptimal
  dualOptimal : DualOptimal

/-- Proof-bearing scope of one dual interpretation. -/
structure ShadowPriceDualInterpretationReceipt where
  adapterId : String
  sourceTheorem : String
  bindingHypothesis : String
  identificationHypothesis : String
  noSlackViolationHypothesis : String
  noProxyFailureHypothesis : String
  concavityOrSubmodularityHypothesis : String
  constraintQualificationHypothesis : String
  nonclaims : List String
  sourceReceiptId : String
  deriving Repr, DecidableEq

/-- Exact imported E8 hypothesis names. -/
def foundationsVComponentShadowPriceHypotheses : List String :=
  [
    "BindingControlComponent",
    "ShadowPriceComponentIdentified",
    "no SlackCollapseViolation",
    "no ProxyFailure"
  ]

/-- The exact E8 component theorem is visible to the adapter layer. -/
def foundationsVComponentShadowPriceTheorem : String :=
  "SixBirdsFoundationsV.Laws.E8ControlPrice.E8_ComponentShadowPrice"

/-- The adapter itself adds no missing premise. -/
theorem dual_interpretation_licensed_of_exact_gates
    (controlGate : ControlPriceDualGate Binding Identified NoSlack NoProxy)
    (kktGate : KKTShadowPriceGate Feasible Concave CQ Primal Dual) :
    Binding ∧ Identified ∧ NoSlack ∧ NoProxy ∧
      Feasible ∧ Concave ∧ CQ ∧ Primal ∧ Dual := by
  exact ⟨controlGate.binding, controlGate.identified,
    controlGate.noSlackViolation, controlGate.noProxyFailure,
    kktGate.feasible, kktGate.concave, kktGate.constraintQualified,
    kktGate.primalOptimal, kktGate.dualOptimal⟩

/-- IP-T10B — a dual or KKT reading is conditional on the named host theorem
and all of its binding, identification, slack, proxy, concavity, and
qualification gates. -/
theorem IP_T10B_dual_interpretation_boundary
    (controlGate : ControlPriceDualGate Binding Identified NoSlack NoProxy)
    (kktGate : KKTShadowPriceGate Feasible Concave CQ Primal Dual) :
    Binding ∧ Identified ∧ NoSlack ∧ NoProxy ∧
      Feasible ∧ Concave ∧ CQ ∧ Primal ∧ Dual :=
  dual_interpretation_licensed_of_exact_gates controlGate kktGate

end InterfacePrice
