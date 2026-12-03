import AuditSurvival.Basic

/-!
# Typed audit specifications

An audit is not forced into a scalar codomain. Its value type may depend on the
package being audited. `AuditFunctional` is the common nondependent special
case used by numerical and ordered diagnostics.
-/

universe uPackage uValue

namespace AuditSurvival

/-- A package-indexed audit with a genuinely typed value family. -/
structure AuditSpec (Package : Type uPackage) where
  auditId : AuditId
  auditClass : AuditClass
  valueKind : AuditValueKind
  Value : Package → Type uValue
  evaluate : (package : Package) → Value package

namespace AuditSpec

/-- Construct a typed audit whose value fibers are all the same type. -/
def constant
    {Package : Type uPackage} {Value : Type uValue}
    (auditId : AuditId)
    (auditClass : AuditClass)
    (valueKind : AuditValueKind)
    (evaluate : Package → Value) : AuditSpec Package where
  auditId := auditId
  auditClass := auditClass
  valueKind := valueKind
  Value := fun _ => Value
  evaluate := evaluate

/-- A proposition-valued audit. -/
def predicate
    {Package : Type uPackage}
    (auditId : AuditId)
    (auditClass : AuditClass)
    (evaluate : Package → Prop) : AuditSpec Package :=
  constant auditId auditClass .predicate evaluate

end AuditSpec

/-- The common nondependent audit-functional special case. -/
structure AuditFunctional (Package : Type uPackage) (Value : Type uValue) where
  auditId : AuditId
  auditClass : AuditClass
  valueKind : AuditValueKind
  evaluate : Package → Value

namespace AuditFunctional

/-- Regard a nondependent audit as a dependent audit with constant fibers. -/
def toAuditSpec
    (audit : AuditFunctional Package Value) : AuditSpec Package :=
  AuditSpec.constant audit.auditId audit.auditClass audit.valueKind audit.evaluate

end AuditFunctional

end AuditSurvival
