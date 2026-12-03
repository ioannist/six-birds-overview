import AuditSurvival.Basic

/-!
# Realizer roles and their corpus source basis

The nine roles are deliberately non-synonymous.  Later credit predicates may
require several roles at once, but the data type does not identify producer,
maintainer, repairer, authorizer, executor, observer, carrier, or transporter.
-/

namespace AuditSurvival

inductive RealizerRole where
  | realizes
  | produces
  | maintains
  | repairs
  | authorizes
  | executes
  | observes
  | carries
  | transports
  deriving Repr, DecidableEq

def allRealizerRoles : List RealizerRole := [
  .realizes, .produces, .maintains, .repairs, .authorizes,
  .executes, .observes, .carries, .transports]

theorem realizerRoleCount : allRealizerRoles.length = 9 := by decide

theorem allRealizerRoles_nodup : allRealizerRoles.Nodup := by decide

structure RoleSourceBasis where
  owner : String
  sourceObject : String
  sourceDeclaration : String
  noncollapseGuard : String
  deriving Repr, DecidableEq

def roleSourceBasis : RealizerRole → RoleSourceBasis
  | .realizes =>
      { owner := "Foundations II / Foundations III",
        sourceObject := "Real relation / model-realization judgment",
        sourceDeclaration := "Real / pica_model_realization",
        noncollapseGuard := "realizer relation != quotient equality or semantic descent" }
  | .produces =>
      { owner := "Foundations III / Foundations V",
        sourceObject := "correct producer / carried source",
        sourceDeclaration := "CorrectProducer / CarriedSource",
        noncollapseGuard := "producer != current realizer, executor, or maintainer" }
  | .maintains =>
      { owner := "Foundations V",
        sourceObject := "self-maintaining reclosure",
        sourceDeclaration := "SelfMaintainingReclosure",
        noncollapseGuard := "realized once != maintained" }
  | .repairs =>
      { owner := "Foundations V",
        sourceObject := "lawful repair step and repair compilation",
        sourceDeclaration := "LawfulRepairStep / RepairMove",
        noncollapseGuard := "repairer != producer; repair != ordinary update" }
  | .authorizes =>
      { owner := "Foundations V / Foundations VII",
        sourceObject := "top-down gate / admission regime",
        sourceDeclaration := "TopDownKernelGateCertified / AdmissionRegime",
        noncollapseGuard := "authorization != execution" }
  | .executes =>
      { owner := "Paper 2 / Foundations VII",
        sourceObject := "attribution and witnessed execution",
        sourceDeclaration := "AttributionData / AttributionEvidence",
        noncollapseGuard := "executor != source; hidden executor defeats full credit" }
  | .observes =>
      { owner := "Paper 2 / Foundations VII",
        sourceObject := "observer accounting and occupancy",
        sourceDeclaration := "AttributionData / ObserverOccupancyRecord",
        noncollapseGuard := "observer != instrument or source" }
  | .carries =>
      { owner := "Foundations V",
        sourceObject := "carried record and instrument",
        sourceDeclaration := "CarriedRecord / CarriedInstrument",
        noncollapseGuard := "carried != environmentally isolated or uncaused" }
  | .transports =>
      { owner := "Paper 2 / Foundations VII",
        sourceObject := "route receipt / peer transport",
        sourceDeclaration := "RouteReceipt / PeerTransport",
        noncollapseGuard := "transport != authorship, ownership, join, or endogeny" }

theorem roleSourceBasis_nonempty (role : RealizerRole) :
    (roleSourceBasis role).owner ≠ "" ∧
    (roleSourceBasis role).sourceObject ≠ "" ∧
    (roleSourceBasis role).sourceDeclaration ≠ "" ∧
    (roleSourceBasis role).noncollapseGuard ≠ "" := by
  cases role <;> decide

/-- These are distinct semantic relation kinds.  Reusing a witness identifier
cannot turn one into another. -/
inductive RelationKind where
  | realization
  | quotientEquality
  | semanticDescent
  deriving Repr, DecidableEq

theorem realizationKind_ne_quotientEquality :
    RelationKind.realization ≠ RelationKind.quotientEquality := by decide

theorem realizationKind_ne_semanticDescent :
    RelationKind.realization ≠ RelationKind.semanticDescent := by decide

end AuditSurvival
