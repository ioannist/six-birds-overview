import TypedWhy.Evidence.BoolProgram
import TypedWhy.Evidence.Proofs
import TypedWhy.Residuals
import TypedWhy.QueryCheck
import TypedWhy.ExplanationFactorization
import TypedWhy.Acquisition
import TypedWhy.HistoryOperations
namespace TypedWhy

structure WhyBridge (m : Nat) where
  source : SourceRef
  /-- Pullback of a declared finite source-model truth interpretation. -/
  sourceTruth : Fin m → Bool

/-- Independently interpreted finite task. In particular, satisfaction is not
closure membership and no explanatory classification is an input field. -/
structure RawTask (n m s o : Nat) where
  context : ContextKey
  theory : HornPackage n
  seedSource : Fin n → SourceRef
  models : ModelScope (Fin m)
  widths : Fin o → Nat
  interpretation : Interpretation (Fin m) n (Fin o) widths
  query : Query n (Fin o) widths
  allowed : Bool
  base : Fin m → Nat
  explanation : Fin m → Nat
  environment : ProgramEnvironment n
  graph : RouteGraph (Fin s)
  finiteGraph : FiniteRouteGraph graph
  start : Fin s
  endpoint : Fin s
  goal : Fin s → Bool
  inherited : List EventPayload
  nativeSources : List SourceRef
  grade : WhyGrade
  bridges : List (WhyBridge m)
  /-- Supplied external evidence relation. No local theorem authenticates it. -/
  occurrence : Nat → List EventPayload → Option (BoolProgram n) → Bool
  occurrenceSource : Nat → SourceRef
  exclusionPolicy : List ScopeExclusion

def RawTask.execution {n m s o : Nat} (T : RawTask n m s o) : ExecutionModel (Fin m) Bool :=
  boolExecution T.environment T.interpretation.atom

def RawTask.truth {n m s o : Nat} (T : RawTask n m s o) : Fin m → Bool :=
  queryTotalization T.interpretation T.query

def RawTask.maskedBase {n m s o : Nat} (T : RawTask n m s o) (x : Fin m) : Option Nat :=
  if T.models.admitted x then some (T.base x) else none

def RawTask.maskedExplanation {n m s o : Nat} (T : RawTask n m s o) (x : Fin m) : Option Nat :=
  if T.models.admitted x then some (T.explanation x) else none

def RawTask.maskedTarget {n m s o : Nat} (T : RawTask n m s o) (x : Fin m) : Option Bool :=
  if T.models.admitted x then some (T.truth x) else none

/-- Raw typed witness data after syntax decoding. Point/run equations, source
bindings, model coverage, and submitted history have not been assumed valid.
Positive proof TERMS are obtained by the preceding proof checker; no proof is
synthesized from a modal status. The original complete packet is retained. -/
structure RawPacket {n m s o : Nat} (T : RawTask n m s o) where
  context : ContextKey
  queryEcho : RawQuery
  modelCatalog : List (Fin m)
  nativeSources : List SourceRef
  proof : Option (SubmittedProofs T.theory)
  program : Option (BoolProgram n)
  programSource : Option SourceRef
  point : Option (RunRow T.execution)
  programRows : Option (List (RunRow T.execution))
  route : Option (Path T.graph T.start T.endpoint)
  history : List EventPayload
  sources : List SourceRef
  bridge : Option (Nat × SourceRef)
  occurrence : Option (Nat × SourceRef)
  exclusions : List ScopeExclusion

def expectedLedger {n m s o : Nat} (T : RawTask n m s o) (p : RawPacket T) : List EventPayload :=
  T.inherited ++ match p.route with | none => [] | some r => r.events

def expectedSources {n m s o : Nat} (T : RawTask n m s o) (p : RawPacket T) : List SourceRef :=
  (expectedLedger T p).flatMap EventPayload.sources ++
  (match p.proof with | none => [] | some q => q.logSources T.seedSource) ++
  (match p.program with | none => [] | some _ => [T.environment.programSource]) ++
  (match p.point with | none => [] | some r => r.trace.map ProgramEvent.source) ++
  (match p.programRows with | none => [] | some rows => rows.flatMap (fun r => r.trace.map ProgramEvent.source)) ++
  (match p.bridge with | none => [] | some b => [b.2]) ++
  (match p.occurrence with | none => [] | some e => [e.2]) ++
  p.exclusions.map ScopeExclusion.source

/-- The independent schema binding is equality of actual data, not digests. -/
def SemanticBinding {n m s o : Nat} (T : RawTask n m s o) (p : RawPacket T) : Prop :=
  p.context = T.context ∧
  p.queryEcho = eraseQuery (finCarrier o) T.query ∧
  p.nativeSources = T.nativeSources ∧
  p.history = expectedLedger T p ∧ p.sources = expectedSources T p

def ProofFieldValid {n m s o : Nat} (T : RawTask n m s o) (p : RawPacket T) : Prop :=
  match p.proof with
  | none => True
  | some d => match T.query with
    | .atom a true => d.CorrectTarget a ∧
        ∀ x, x ∈ T.models.carrier.elements → T.models.admitted x = true →
          T.theory.Models (T.interpretation.atom x)
    | _ => False

def ProgramFieldValid {n m s o : Nat} (T : RawTask n m s o) (p : RawPacket T) : Prop :=
  match p.program with
  | none => p.programSource = none ∧ p.point.isNone = true ∧ p.programRows.isNone = true
  | some code => p.programSource = some T.environment.programSource ∧ code.admitted T.environment = true ∧
      (match p.point with
       | none => True
       | some row => RunRowValid T.models.admitted (T.query.eval T.interpretation) code row) ∧
      (match p.programRows with
       | none => True
       | some rows => ProgramRowsValid T.models.admitted (T.query.eval T.interpretation) code rows)

def BridgeFieldValid {n m s o : Nat} (T : RawTask n m s o) (p : RawPacket T) : Prop :=
  match p.bridge with
  | none => True
  | some (i,source) =>
    match T.bridges[i]? with
    | none => False
    | some b => source = b.source ∧
        ∀ x, x ∈ T.models.carrier.elements → T.models.admitted x = true →
          b.sourceTruth x = true ∧ T.query.eval T.interpretation x = some true

def OccurrenceFieldValid {n m s o : Nat} (T : RawTask n m s o) (p : RawPacket T) : Prop :=
  match p.occurrence with
  | none => True
  | some (i,source) => source = T.occurrenceSource i ∧ T.occurrence i (expectedLedger T p) p.program = true

/-- Material supplied for a requested evidence kind; this is NOT semantic
truth and is defined before either WhyReceipt or normalizeWhy exists. -/
def EvidenceSupplied {n m s o : Nat} (T : RawTask n m s o) (p : RawPacket T) : EvidenceKind → Prop
  | .pointOutput => p.point.isSome = true
  | .programAgreement => p.programRows.isSome = true
  | .derivation => p.proof.isSome = true
  | .modalClassification => T.models.Inhabited
  | .modelCoverage => Coverage (fun m => T.models.admitted m = true) p.modelCatalog
  | .interpretedBridge => p.bridge.isSome = true
  | .occurrence => p.occurrence.isSome = true
  | .publicCredit => False

/-- Maximum of the actual SUBMITTED traces. An empty family is no budget
witness. This does not count the work of this normalizer or of proof search. -/
def submittedTimes {n m s o : Nat} {T : RawTask n m s o} (p : RawPacket T) : List Nat :=
  (match p.point with | none => [] | some r => [r.trace.length]) ++
  (match p.programRows with | none => [] | some rs => rs.map (fun r => r.trace.length))

def measuredTime {n m s o : Nat} {T : RawTask n m s o} (p : RawPacket T) : Nat :=
  (submittedTimes p).foldl Nat.max 0

def BudgetSupported {n m s o : Nat} (T : RawTask n m s o) (p : RawPacket T) : Prop :=
  match T.grade.budget with
  | none => False
  | some b => submittedTimes p ≠ [] ∧ measuredTime p ≤ b

/-- Original task predicates for the explanatory legs and reachability;
evidence slots retain the actual supply requirement rather than treating an
unsubmitted proof as if it were present. -/
def SlotSupported {n m s o : Nat} (T : RawTask n m s o) (p : RawPacket T) : WhySlot → Prop
  | .scope => QueryEligible T.models T.interpretation T.query T.allowed p.modelCatalog
  | .nonempty => T.models.Inhabited
  | .sourceFactor => Factors T.maskedBase T.maskedExplanation
  | .targetFactor => Factors T.maskedExplanation T.maskedTarget
  | .targetReach => ReachableGoal T.graph T.start (fun s => T.goal s = true)
  | .evidence k => EvidenceSupplied T p k
  | .budget => BudgetSupported T p

/-- A scope exclusion never removes a required slot and never proves it. -/
def ExclusionsValid {n m s o : Nat} (T : RawTask n m s o) (p : RawPacket T) : Prop :=
  (p.exclusions.map ScopeExclusion.slot).Nodup ∧
  ∀ e, e ∈ p.exclusions → e ∈ T.exclusionPolicy ∧ e.context = T.context ∧
    e.slot ∈ formObligations T.grade ∧ ¬ SlotSupported T p e.slot

/-- Raw validity is stated before normalization and consists only of actual
query eligibility, binding, and independently interpreted witness conditions. -/
def RawValid {n m s o : Nat} (T : RawTask n m s o) (p : RawPacket T) : Prop :=
  SemanticBinding T p ∧
  QueryEligible T.models T.interpretation T.query T.allowed p.modelCatalog ∧
  ProofFieldValid T p ∧ ProgramFieldValid T p ∧ BridgeFieldValid T p ∧
  OccurrenceFieldValid T p ∧ ExclusionsValid T p

/-- Witness-relative realization of the REQUESTED grade, not receipt validity. -/
def RawRealizes {n m s o : Nat} (T : RawTask n m s o) (p : RawPacket T) : Prop :=
  RawValid T p ∧ ∀ s, s ∈ formObligations T.grade → slotRequired T.grade s = true → SlotSupported T p s

end TypedWhy
