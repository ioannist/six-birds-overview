import AuditSurvival.Registry.Status

/-!
# Generic typed survival certificates

This module provides the common wrapper.  The mathematically informative
fields live in the specialised equality, predicate, order, metric, and
structural certificates.
-/

universe uSource uTarget uCandidate

namespace AuditSurvival

/-- A dependent proof receipt retaining the exact proposition proved by a
canonical source theorem.  Unlike a caller-supplied panel field, the public
evidence surfaces below construct these receipts internally. -/
structure CanonicalProof where
  statement : Prop
  proof : statement

/-- A dependent receipt for canonical source results that may themselves be
data-bearing `Type`s rather than propositions. -/
structure CanonicalArtifact where
  Carrier : Sort 2
  value : Carrier

/-- A low-level proof-bearing bundle used by the specialised wrappers below.

This type is deliberately *not* an admission token: its proposition is supplied
by the caller.  `AnySurvivalCertificate` in `Survival.Admission` is the closed,
indexed sum of semantic certificate forms accepted by AST-T0. -/
structure SurvivalCertificate
    {SourcePackage : Type uSource}
    {TargetPackage : Type uTarget}
    (sourceAudit : AuditSpec SourcePackage)
    (targetAudit : AuditSpec TargetPackage)
    (transform : TransformSpec SourcePackage TargetPackage)
    (scope : TypedScope SourcePackage)
    (kind : SurvivalKind) where
  adapter : AdapterContract
  statement : Prop
  witness : statement

/-- Proof that no adapter satisfying a declared policy exists. -/
structure NoAdapterCertificate
    {SourcePackage : Type uSource}
    {TargetPackage : Type uTarget}
    {sourceAudit : AuditSpec SourcePackage}
    {targetAudit : AuditSpec TargetPackage}
    {transform : TransformSpec SourcePackage TargetPackage}
    (scope : TypedScope SourcePackage)
    (policy : AdapterPolicy sourceAudit targetAudit transform) where
  reason : String
  impossible : policy.Candidate → False

/-- Registry metadata without a semantic proposition or proof. -/
structure BareSurvivalClaim where
  sourceAuditId : AuditId
  targetAuditId : AuditId
  transformId : TransformId
  adapterId : AdapterId
  scopeId : ScopeId
  requestedKind : SurvivalKind
  deriving Repr, DecidableEq

end AuditSurvival
