import InterfacePrice.Basic

namespace InterfacePrice

inductive GoalKind where
  | exactDeterministicDescent
  | fixedTopUniversalStochasticComposability
  | allTopUniversalStochasticComposability
  | positiveToleranceApproximateRepair
  | realizedRouteExact
  deriving Repr, DecidableEq

structure GoalContract where
  goalId : String
  name : String
  kind : GoalKind
  scope : ScopeContract
  targetAudit : String
  sourceOwner : String
  formalGrade : FormalTrustGrade
  secondaryOnly : Bool := false
  deriving Repr, DecidableEq

private def deterministicScope : ScopeContract :=
  { scopeId := "finite-reached-deterministic-exact"
    carrierScope := "finite carrier and reached quotient"
    fixedCoordinates := ["carrier", "deterministic update", "target readout"]
    varyingCoordinates := ["declared interface candidate"]
    quantifierRegime := .allSameFiberPairs
    metricOrAdapter := "exact reached factorization" }

private def fixedTopScope : ScopeContract :=
  { scopeId := "finite-stochastic-fixed-top-universal-incoming"
    carrierScope := "finite stochastic carrier"
    fixedCoordinates := ["downstream segment B", "top observer h"]
    varyingCoordinates := ["incoming segment A", "interface candidate"]
    quantifierRegime := .allIncomingRoutes
    metricOrAdapter := "top-relative lumpability / downstream factorization" }

private def allTopScope : ScopeContract :=
  { scopeId := "finite-stochastic-all-top-universal"
    carrierScope := "finite stochastic carrier"
    fixedCoordinates := ["downstream segment B"]
    varyingCoordinates := ["incoming segment A", "top coarsening", "interface candidate"]
    quantifierRegime := .allTopCoarsenings
    metricOrAdapter := "ordinary strong lumpability" }

private def toleranceScope : ScopeContract :=
  { scopeId := "finite-declared-tolerance-family"
    carrierScope := "finite declared candidate family"
    fixedCoordinates := ["audit", "metric", "threshold", "source domain", "observer"]
    varyingCoordinates := ["admissible interface candidate"]
    quantifierRegime := .finiteThresholdFamily
    metricOrAdapter := "declared audit adapter" }

private def realizedScope : ScopeContract :=
  { scopeId := "single-realized-route"
    carrierScope := "one finite direct/staged route"
    fixedCoordinates := ["A", "B", "intermediate package", "top observer"]
    varyingCoordinates := ["selected interface candidate"]
    quantifierRegime := .instanceRelative
    metricOrAdapter := "route mismatch RM" }

def goalContracts : List GoalContract :=
  [ { goalId := "IP-G1", name := "Exact deterministic descent",
      kind := .exactDeterministicDescent, scope := deterministicScope,
      targetAudit := "fiber constancy / reached factorization",
      sourceOwner := "P1/P3", formalGrade := .kernelVerified },
    { goalId := "IP-G2", name := "Fixed-top universal stochastic composability",
      kind := .fixedTopUniversalStochasticComposability, scope := fixedTopScope,
      targetAudit := "L_{f→h}(B)=0",
      sourceOwner := "P4", formalGrade := .kernelVerified },
    { goalId := "IP-G3", name := "All-top universal stochastic composability",
      kind := .allTopUniversalStochasticComposability, scope := allTopScope,
      targetAudit := "L_f(B)=0",
      sourceOwner := "P3/P4", formalGrade := .kernelVerified },
    { goalId := "IP-G4", name := "Positive-tolerance approximate repair",
      kind := .positiveToleranceApproximateRepair, scope := toleranceScope,
      targetAudit := "declared audit ≤ η",
      sourceOwner := "P3/P6/P7", formalGrade := .kernelVerified },
    { goalId := "IP-G5", name := "One realized route is exact",
      kind := .realizedRouteExact, scope := realizedScope,
      targetAudit := "RM(A,B)=0",
      sourceOwner := "P4/P6", formalGrade := .kernelVerified,
      secondaryOnly := true } ]

theorem goalContracts_count : goalContracts.length = 5 := by decide

theorem goalContractIds_nodup : (goalContracts.map (fun g => g.goalId)).Nodup := by
  decide

theorem realizedRouteGoal_is_secondary :
    (goalContracts.get ⟨4, by decide⟩).secondaryOnly = true := by decide

end InterfacePrice
