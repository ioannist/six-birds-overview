import AuditSurvival.Transform

universe uSource uTarget

namespace AuditSurvival

inductive QuantifierMode where
  | universal
  | existentialCountermodel
  | conditionalUniversal
  | finiteRegistry
  deriving Repr, DecidableEq

structure QuantifierScope where
  scopeId : ScopeId
  fixedCoordinates : List PackageCoordinate
  varyingCoordinates : List PackageCoordinate
  mode : QuantifierMode
  statement : String
  deriving Repr

/-- A typed scope determines which source packages a theorem quantifies over. -/
structure TypedScope (Package : Type uSource) where
  metadata : QuantifierScope
  Holds : Package → Prop

namespace TypedScope

/-- The unrestricted scope over one package carrier. -/
def all
    {Package : Type uSource}
    (scopeId : ScopeId)
    (statement : String := "all source packages") : TypedScope Package where
  metadata := {
    scopeId := scopeId
    fixedCoordinates := []
    varyingCoordinates := []
    mode := .universal
    statement := statement
  }
  Holds := fun _ => True

end TypedScope

/-- Composition needs an explicit proof that the first transformation lands in
    the scope required by the second certificate. -/
structure ScopeMap
    {A : Type uSource} {B : Type uTarget}
    (sourceScope : TypedScope A)
    (targetScope : TypedScope B)
    (transform : TransformSpec A B) where
  preserves : ∀ a, sourceScope.Holds a → targetScope.Holds (transform.run a)

namespace ScopeMap

/-- Any transformation maps into a scope known to hold for every target. -/
def intoAll
    {A : Type uSource} {B : Type uTarget}
    (sourceScope : TypedScope A)
    (targetScope : TypedScope B)
    (transform : TransformSpec A B)
    (targetAll : ∀ b, targetScope.Holds b) :
    ScopeMap sourceScope targetScope transform where
  preserves := fun a _ => targetAll (transform.run a)

end ScopeMap

end AuditSurvival
