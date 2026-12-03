
namespace AuditSurvival

abbrev AuditId := String
abbrev TransformId := String
abbrev AdapterId := String
abbrev PackageId := String
abbrev ScopeId := String
abbrev SourceId := String
abbrev ActorId := String
abbrev WitnessId := String
abbrev HistoryId := String
abbrev ComparisonId := String
abbrev TheoremId := String

inductive AuditClass where
  | numericalOrStructural
  | actionOrSetValued
  | provenance
  | realizer
  deriving Repr, DecidableEq

inductive AuditValueKind where
  | number
  | predicate
  | setValue
  | partition
  | filtration
  | monoidAction
  | receiptHistory
  | realizerRecord
  deriving Repr, DecidableEq

inductive FormalTrustGrade where
  | kernelReplayed
  | writtenUncompiledStaticAudit
  | paperOnly
  | sourceIndexOnly
  | recoveredArchiveQualified
  deriving Repr, DecidableEq

inductive TheoremDisposition where
  | importedTheorem
  | transportedCorollary
  | newTheorem
  | exactFiniteClassification
  | countermodel
  | paperOnlySource
  | certificateBoundary
  deriving Repr, DecidableEq

end AuditSurvival
