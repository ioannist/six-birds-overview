import AuditSurvival.Survival.Core

/-!
# Phase-4 proof-bearing survival forms

Append-only, accumulating, invalid-deletion, and four-way statuses receive
formal proof objects in Phase 4.
-/

universe uSource uTarget uValue

namespace AuditSurvival

structure AppendOnlySurvivalCertificate (History : Type uValue) where
  Extends : History → History → Prop
  source : History
  target : History
  «extends» : Extends source target

structure AccumulativeSurvivalCertificate (Ledger : Type uValue) where
  combine : Ledger → Ledger → Ledger
  zero : Ledger
  associative : ∀ a b c, combine (combine a b) c = combine a (combine b c)
  zeroLeft : ∀ a, combine zero a = a
  zeroRight : ∀ a, combine a zero = a

structure InvalidUnderDeletionCertificate where
  Valid : Prop
  SilentDeletion : Prop
  validExcludesSilentDeletion : Valid → ¬ SilentDeletion

structure FourWayCertificate where
  Property : Type
  preservesFalse : Property
  preservesTrue : Property
  strengthens : Property
  weakensOrDestroys : Property
  pairwiseWitness : Prop
  witness : pairwiseWitness

namespace AppendOnlySurvivalCertificate

def toSurvivalCertificate
    {History : Type uValue}
    {SourcePackage : Type uSource} {TargetPackage : Type uTarget}
    (sourceAudit : AuditSpec SourcePackage)
    (targetAudit : AuditSpec TargetPackage)
    (transform : TransformSpec SourcePackage TargetPackage)
    (scope : TypedScope SourcePackage)
    (adapter : AdapterContract)
    (certificate : AppendOnlySurvivalCertificate History) :
    SurvivalCertificate sourceAudit targetAudit transform scope .appendOnly where
  adapter := adapter
  statement := certificate.Extends certificate.source certificate.target
  witness := certificate.«extends»

end AppendOnlySurvivalCertificate

namespace AccumulativeSurvivalCertificate

def toSurvivalCertificate
    {Ledger : Type uValue}
    {SourcePackage : Type uSource} {TargetPackage : Type uTarget}
    (sourceAudit : AuditSpec SourcePackage)
    (targetAudit : AuditSpec TargetPackage)
    (transform : TransformSpec SourcePackage TargetPackage)
    (scope : TypedScope SourcePackage)
    (adapter : AdapterContract)
    (certificate : AccumulativeSurvivalCertificate Ledger) :
    SurvivalCertificate sourceAudit targetAudit transform scope .accumulative where
  adapter := adapter
  statement := ∀ a b c,
    certificate.combine (certificate.combine a b) c =
      certificate.combine a (certificate.combine b c)
  witness := certificate.associative

end AccumulativeSurvivalCertificate

namespace InvalidUnderDeletionCertificate

def toSurvivalCertificate
    {SourcePackage : Type uSource} {TargetPackage : Type uTarget}
    (sourceAudit : AuditSpec SourcePackage)
    (targetAudit : AuditSpec TargetPackage)
    (transform : TransformSpec SourcePackage TargetPackage)
    (scope : TypedScope SourcePackage)
    (adapter : AdapterContract)
    (certificate : InvalidUnderDeletionCertificate) :
    SurvivalCertificate sourceAudit targetAudit transform scope
      .invalidUnderDeletion where
  adapter := adapter
  statement := certificate.Valid → ¬ certificate.SilentDeletion
  witness := certificate.validExcludesSilentDeletion

end InvalidUnderDeletionCertificate

end AuditSurvival
