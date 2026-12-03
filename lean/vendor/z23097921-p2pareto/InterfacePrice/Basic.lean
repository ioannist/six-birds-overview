/-!
# InterfacePrice.Basic

Phase-0 contract vocabulary for Paper 8.  These declarations freeze types and
registry metadata; they do not claim the later theorem families as proved.
-/

namespace InterfacePrice

inductive FormalTrustGrade where
  | contractFrozenUnproved
  | writtenUncompiledDeepStaticAuditPassed
  | kernelVerified
  | paperLevelExternal
  deriving Repr, DecidableEq

inductive QuantifierRegime where
  | instanceRelative
  | allSourceStates
  | allSameFiberPairs
  | allIncomingRoutes
  | allTopCoarsenings
  | finiteThresholdFamily
  deriving Repr, DecidableEq

inductive QuoteLifecycleStage where
  | candidateFamily
  | feasibleSet
  | paretoQuote
  | selectedRoute
  | acquisitionValuation
  | historicalReceipt
  | compiledCapability
  deriving Repr, DecidableEq

structure ScopeContract where
  scopeId : String
  carrierScope : String
  fixedCoordinates : List String
  varyingCoordinates : List String
  quantifierRegime : QuantifierRegime
  metricOrAdapter : String
  deriving Repr, DecidableEq

structure SourceOwnershipReceipt where
  sourceOwner : String
  sourceDeclaration : String
  formalGrade : FormalTrustGrade
  sourceHash : String
  deriving Repr, DecidableEq

def nonblank (s : String) : Prop := s ≠ ""

end InterfacePrice
