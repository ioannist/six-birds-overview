import AuditSurvival.Scope
import AuditSurvival.Audit

universe uSource uMiddle uTarget uSourceValue uMiddleValue uTargetValue uCandidate

namespace AuditSurvival

inductive AdapterKind where
  | identity
  | deterministicPostcomposition
  | reachedImage
  | quotientHomomorphism
  | orderMap
  | sameCarrierMetric
  | carrierEquivalence
  | semiconjugacy
  | quotientImage
  | subobjectInclusion
  | historyEmbedding
  | receiptTransport
  | forgetfulProjection
  | supportRestriction
  | noAdapter
  deriving Repr, DecidableEq

/-- Registry-level adapter metadata. -/
structure AdapterContract where
  adapterId : AdapterId
  kind : AdapterKind
  sourceDescription : String
  targetDescription : String
  contract : String
  deriving Repr

namespace AdapterContract

/-- Ordered composition of adapter metadata. -/
def «then» (first second : AdapterContract) : AdapterContract where
  adapterId := first.adapterId ++ ";" ++ second.adapterId
  kind := second.kind
  sourceDescription := first.sourceDescription
  targetDescription := second.targetDescription
  contract := first.contract ++ " THEN " ++ second.contract

end AdapterContract

/-- A relation between source and target audit values along one typed
transformation. -/
structure ComparisonAdapter
    {SourcePackage : Type uSource}
    {TargetPackage : Type uTarget}
    (sourceAudit : AuditSpec SourcePackage)
    (targetAudit : AuditSpec TargetPackage)
    (transform : TransformSpec SourcePackage TargetPackage) where
  metadata : AdapterContract
  Rel : (source : SourcePackage) →
    sourceAudit.Value source →
    targetAudit.Value (transform.run source) → Prop

/-- A proof-bearing value transport along a package transformation. -/
structure ValueTransportAdapter
    {SourcePackage : Type uSource}
    {TargetPackage : Type uTarget}
    (sourceAudit : AuditSpec SourcePackage)
    (targetAudit : AuditSpec TargetPackage)
    (transform : TransformSpec SourcePackage TargetPackage) where
  metadata : AdapterContract
  transport : (source : SourcePackage) →
    sourceAudit.Value source →
    targetAudit.Value (transform.run source)

namespace ValueTransportAdapter

/-- Identity value transport for one audit. -/
def identity
    {Package : Type uSource}
    (audit : AuditSpec Package)
    (transformId : TransformId := "identity") :
    ValueTransportAdapter audit audit
      (TransformSpec.identity transformId "package") where
  metadata := {
    adapterId := "identity"
    kind := .identity
    sourceDescription := "audit value"
    targetDescription := "same audit value"
    contract := "identity value transport"
  }
  transport := fun _ value => value

/-- Adapter composition is accepted only when the middle package and audit
fibers match definitionally. -/
def «then»
    {A : Type uSource} {B : Type uMiddle} {C : Type uTarget}
    (sourceAudit : AuditSpec A)
    (middleAudit : AuditSpec B)
    (targetAudit : AuditSpec C)
    (firstTransform : TransformSpec A B)
    (secondTransform : TransformSpec B C)
    (first : ValueTransportAdapter sourceAudit middleAudit firstTransform)
    (second : ValueTransportAdapter middleAudit targetAudit secondTransform) :
    ValueTransportAdapter sourceAudit targetAudit
      (firstTransform.«then» secondTransform) where
  metadata := first.metadata.«then» second.metadata
  transport := fun source value =>
    second.transport (firstTransform.run source) (first.transport source value)

/-- Every value transport induces an equality comparison against its image. -/
def toEqualityComparison
    {A : Type uSource} {B : Type uTarget}
    {sourceAudit : AuditSpec A}
    {targetAudit : AuditSpec B}
    {transform : TransformSpec A B}
    (adapter : ValueTransportAdapter sourceAudit targetAudit transform) :
    ComparisonAdapter sourceAudit targetAudit transform where
  metadata := adapter.metadata
  Rel := fun source sourceValue targetValue =>
    adapter.transport source sourceValue = targetValue

@[simp] theorem then_transport
    {A : Type uSource} {B : Type uMiddle} {C : Type uTarget}
    (sourceAudit : AuditSpec A)
    (middleAudit : AuditSpec B)
    (targetAudit : AuditSpec C)
    (firstTransform : TransformSpec A B)
    (secondTransform : TransformSpec B C)
    (first : ValueTransportAdapter sourceAudit middleAudit firstTransform)
    (second : ValueTransportAdapter middleAudit targetAudit secondTransform)
    (source : A)
    (value : sourceAudit.Value source) :
    («then» sourceAudit middleAudit targetAudit firstTransform secondTransform
      first second).transport source value =
      second.transport (firstTransform.run source) (first.transport source value) := rfl

end ValueTransportAdapter

/-- A declared policy describes the candidate adapter data that would count as
lawful.  A no-adapter theorem is always relative to such a policy. -/
structure AdapterPolicy
    {SourcePackage : Type uSource}
    {TargetPackage : Type uTarget}
    (sourceAudit : AuditSpec SourcePackage)
    (targetAudit : AuditSpec TargetPackage)
    (transform : TransformSpec SourcePackage TargetPackage) where
  policyId : String
  Candidate : Type uCandidate
  policyStatement : String

end AuditSurvival
