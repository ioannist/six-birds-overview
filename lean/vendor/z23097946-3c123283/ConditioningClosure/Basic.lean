import LadderCompose.AllCore

namespace ConditioningClosure

open LadderCompose

inductive ContractStatus where
  | contractFrozen
  | mathProvedWrittenUncompiled
  | kernelVerified
  | refuted
  | conditional
  | paperOnly
  deriving Repr, DecidableEq

inductive TheoremId where
  | CC_T0 | CC_T1 | CC_T2 | CC_T3 | CC_T4 | CC_T5
  | CC_T6 | CC_T7 | CC_T8 | CC_T9 | CC_T10 | CC_T11
  deriving Repr, DecidableEq

inductive RobustnessAxis where
  | residual
  | parametric
  | multiplicity
  | selection
  | apparatusGenealogy
  deriving Repr, DecidableEq

inductive PerturbationClass where
  | noPerturbation
  | kernelOnly
  | liftOnly
  | kernelAndLift
  | stationarySelectorChange
  | supportPreserving
  | closedClassPreserving
  | unrestrictedStochastic
  | lensRefinement
  | lensCoarsening
  | topObserverChange
  | sourceDomainRestriction
  | futureEventRefinement
  | currentEventRefinement
  | projectionPlacementChange
  | structuralFactorizationPreserving
  | ordinaryLumpabilityPreserving
  | prototypeCorrectPreserving
  | sourceSupportFixed
  | topObserverFixed
  | projectionPlacementFixed
  | sharedFinalLiftPreserving
  deriving Repr, DecidableEq

inductive PrototypeConvention where
  | uniformOnFiber
  | stationaryConditional
  | explicitlySupplied
  deriving Repr, DecidableEq

inductive ZeroMassPolicy where
  | rejectCandidate
  | useDeclaredFallback
  | requirePositiveBlockFloor
  deriving Repr, DecidableEq

inductive StationarySelectorRule where
  | uniqueStationaryLaw
  | declaredExtreme
  | declaredMixture
  | externalRule
  | explicitWitness
  deriving Repr, DecidableEq

inductive StationaryUniquenessStatus where
  | uniqueCertified
  | nonuniqueDeclaredChoice
  | notCertified
  deriving Repr, DecidableEq

inductive StationarySupportPolicy where
  | positiveOnEveryState
  | positiveOnReachedBlocks
  | allowZeroMassWithFallback
  deriving Repr, DecidableEq

inductive AuditConvention where
  | residual
  | idempotenceDefect
  | retention
  | ordinaryLumpability
  | topRelativeLumpability
  | prototypeMisfit
  | routeMismatch
  | custom
  deriving Repr, DecidableEq

inductive ZeroMechanism where
  | structuralFactorization
  | ordinaryLumpability
  | prototypeCorrectArrival
  | arrivalCancellation
  | supportRelativeBlindness
  | topObserverCancellation
  | projectionPlacement
  | sharedFinalLift
  deriving Repr, DecidableEq

inductive AdapterStatus where
  | historicalEvidence
  | canonicalTypedDependency
  deriving Repr, DecidableEq

structure SourceAdapter where
  sourceId : String
  theoremId : String
  sourcePath : String
  importedMeaning : String
  status : AdapterStatus
  deriving Repr, DecidableEq

structure ConditioningReceipt where
  packageId : String
  perturbedCoordinates : List PerturbationClass
  comparisonAdapter : String
  normConvention : String
  radiusPolicy : String
  robustnessAxis : RobustnessAxis
  selectorPolicy : String
  supportPolicy : String
  zeroMassPolicy : ZeroMassPolicy
  candidateFamilyId : String
  thresholdPolicy : String
  sourceIds : List String
  auditIds : List String
  residuals : List String
  nonclaims : List String
  deriving Repr, DecidableEq


/-- The complete package context named by every terminal conditioning claim.
This is an integration record: numerical theorems may use only a subset of
these fields, but no public robustness claim is allowed to leave their status
implicit. -/
structure ConditioningPackage where
  packageId : String
  carrierId : String
  kernelId : String
  lensId : String
  liftId : String
  horizon : Nat
  prototypeConvention : PrototypeConvention
  selectorRule : StationarySelectorRule
  uniquenessStatus : StationaryUniquenessStatus
  supportPolicy : StationarySupportPolicy
  zeroMassPolicy : ZeroMassPolicy
  auditConvention : AuditConvention
  sourceDomainId : String
  topObserverId : String
  eventLanguageId : String
  deriving Repr, DecidableEq

/-- The minimum named-field condition for a public conditioning receipt.
Fields that do not apply to a particular axis are filled by an explicit
`not_applicable` or `none` tag rather than silently omitted. Perturbation,
radius, source, audit, residual, and nonclaim coordinates are therefore all
represented explicitly. -/
def ConditioningReceipt.RequiredFieldsNamed
    (r : ConditioningReceipt) : Prop :=
  r.packageId ≠ "" ∧
  r.perturbedCoordinates ≠ [] ∧
  r.comparisonAdapter ≠ "" ∧
  r.normConvention ≠ "" ∧
  r.radiusPolicy ≠ "" ∧
  r.selectorPolicy ≠ "" ∧
  r.supportPolicy ≠ "" ∧
  r.candidateFamilyId ≠ "" ∧
  r.thresholdPolicy ≠ "" ∧
  r.sourceIds ≠ [] ∧
  r.auditIds ≠ [] ∧
  r.residuals ≠ [] ∧
  r.nonclaims ≠ []

/-- An official conditioning claim is, by construction, a mathematical
package together with a typed receipt and a named conclusion. This prevents
the bare adjective `robust` from entering the public theorem surface. -/
structure ConditioningClaim where
  claimId : String
  conclusionTag : String
  package : ConditioningPackage
  receipt : ConditioningReceipt
  packageMatch : receipt.packageId = package.packageId
  receiptComplete : receipt.RequiredFieldsNamed

/-- CC-T0: every public conditioning claim exposes its package identity,
perturbation class, comparison adapter, norm, robustness axis, selector and
support policies, candidate/threshold declarations, sources, audits,
residuals, and nonclaims through one typed receipt. -/
theorem CC_T0_conditioning_package_and_receipt_normal_form
    (c : ConditioningClaim) :
    c.receipt.packageId = c.package.packageId ∧
    c.receipt.RequiredFieldsNamed :=
  ⟨c.packageMatch, c.receiptComplete⟩

end ConditioningClosure
