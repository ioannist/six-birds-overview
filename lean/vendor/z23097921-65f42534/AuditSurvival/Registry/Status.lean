
import AuditSurvival.Adapter

namespace AuditSurvival

inductive SurvivalKind where
  | accumulative
  | antitone
  | appendOnly
  | conditional
  | destroyedArbitrarilyClose
  | forwardPreserved
  | fourWay
  | interleaved
  | invalidUnderDeletion
  | invariant
  | lipschitz
  | mechanismRelative
  | monotone
  | noAdapter
  | nonexpansive
  | nonmonotone
  | notReflected
  | quotientImage
  | reflected
  | repairedExactly
  | structuralTransport
  | subobject
  deriving Repr, DecidableEq

end AuditSurvival
