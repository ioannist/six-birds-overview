import TypedWhy.Evidence
import TypedWhy.FiniteSearch
namespace TypedWhy

/-- Exhaustive task-local vocabulary. Unknown wire names have no constructor. -/
inductive WhySlot where
  | scope | nonempty | sourceFactor | targetFactor | targetReach
  | evidence (kind : EvidenceKind)
  | budget
  deriving DecidableEq, Repr

def evidenceNumber : EvidenceKind → Nat
  | .pointOutput => 0 | .programAgreement => 1 | .derivation => 2
  | .modalClassification => 3 | .modelCoverage => 4 | .interpretedBridge => 5
  | .occurrence => 6 | .publicCredit => 7

def WhySlot.identifier : WhySlot → Nat
  | .scope => 0 | .nonempty => 1 | .sourceFactor => 2 | .targetFactor => 3
  | .targetReach => 4 | .evidence k => 10 + evidenceNumber k | .budget => 40

def allWhySlots : List WhySlot :=
  [.scope,.nonempty,.sourceFactor,.targetFactor,.targetReach,
   .evidence .pointOutput,.evidence .programAgreement,.evidence .derivation,
   .evidence .modalClassification,.evidence .modelCoverage,.evidence .interpretedBridge,
   .evidence .occurrence,.evidence .publicCredit,.budget]

theorem allWhySlots_distinct : (allWhySlots.map WhySlot.identifier).Nodup := by decide

structure WhyGrade where
  requested : List EvidenceKind
  requireExplanation : Bool
  requireReachability : Bool
  budget : Option Nat
  deriving DecidableEq, Repr

def slotFormed (g : WhyGrade) : WhySlot → Bool
  | .scope | .nonempty | .sourceFactor | .targetFactor => true
  | .targetReach => g.requireReachability
  | .evidence k => decide (k ∈ g.requested)
  | .budget => g.budget.isSome

def slotRequired (g : WhyGrade) : WhySlot → Bool
  | .scope | .nonempty => false
  | .sourceFactor | .targetFactor => g.requireExplanation
  | .targetReach => g.requireReachability
  | .evidence k => decide (k ∈ g.requested)
  | .budget => g.budget.isSome

def formObligations (g : WhyGrade) : List WhySlot := allWhySlots.filter (slotFormed g)

theorem formObligations_exact (g : WhyGrade) (s : WhySlot) :
    s ∈ formObligations g ↔ s ∈ allWhySlots ∧ slotFormed g s = true := by
  simp [formObligations]

/-- Residual semantics exists independently of the status assignment. -/
structure ResidualMeaning where
  predicate : Prop
  CounterWitness : Type
  counterSound : CounterWitness → ¬ predicate
  quantity : Nat
  bound : Nat
  numericMeaning : Option (PLift (predicate ↔ quantity ≤ bound))

/-- Scope exclusion is policy-relative data and deliberately has no proof of P. -/
structure ScopeExclusion where
  context : ContextKey
  slot : WhySlot
  source : SourceRef
  reason : String
  deriving DecidableEq, Repr

inductive ResidualEvidence (M : ResidualMeaning) where
  | resolved (proof : M.predicate)
  | bounded (interpretation : M.predicate ↔ M.quantity ≤ M.bound)
      (inequality : M.quantity ≤ M.bound)
  | exposedModulus (split : M.CounterWitness)
  | requiresBridge (source : SourceRef)
  | unchecked
  | blocked (refutation : ¬ M.predicate)
  | outsideScope (license : ScopeExclusion)

def ResidualEvidence.discharged {M : ResidualMeaning} : ResidualEvidence M → Bool
  | .resolved _ | .bounded _ _ => true
  | _ => false

theorem residual_discharge_sound {M : ResidualMeaning} (r : ResidualEvidence M)
    (h : r.discharged = true) : M.predicate := by
  cases r with
  | resolved hp => exact hp
  | bounded he hp => exact he.mpr hp
  | exposedModulus _ => cases h
  | requiresBridge _ => cases h
  | unchecked => cases h
  | blocked _ => cases h
  | outsideScope _ => cases h

structure TotalResidualAssignment (g : WhyGrade) (meaning : WhySlot → ResidualMeaning) where
  evidenceAt : (slot : WhySlot) → slot ∈ formObligations g → ResidualEvidence (meaning slot)

/-- Coverage is by dependent indexing over the actually formed slots, not
an unchecked dictionary declared complete. Resolution implies its own predicate. -/
theorem TW_T4_residuals (g : WhyGrade) (meaning : WhySlot → ResidualMeaning)
    (assignment : TotalResidualAssignment g meaning) :
    ∀ s, ∀ hs : s ∈ formObligations g,
      (assignment.evidenceAt s hs).discharged = true → (meaning s).predicate := by
  intro s hs h
  exact residual_discharge_sound (assignment.evidenceAt s hs) h

theorem status_not_discharge :
    ∃ M : ResidualMeaning, Nonempty (ResidualEvidence M) ∧ ¬ M.predicate := by
  refine ⟨⟨False,Empty,(fun e => nomatch e),0,0,none⟩,⟨.unchecked⟩,?_⟩
  intro h; exact h

end TypedWhy
