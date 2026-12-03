import BeforeBirds.Basic
import BeforeBirds.Prices

/-!
# Proof-carrying source, provision, payment, bridge, audit, attribution,
residual, and nonclaim data

The witness structures certify internal record conditions only.  They do not
establish external-world truth merely by inhabiting a Lean type.
-/
namespace BeforeBirds

inductive SourceKind where
  | native
  | external
  | inherited
  | recognized
  | generated
  deriving Repr, DecidableEq, BEq

structure SourceEntry where
  sourceId : SourceId
  sourceKind : SourceKind
  version : String
  subject : String
  disposition : CurrentDisposition
  deriving Repr, DecidableEq, BEq

structure SourceWitness (entry : SourceEntry) where
  accepted : entry.disposition = .accepted
  versionNamed : entry.version ≠ ""
  subjectNamed : entry.subject ≠ ""

inductive ProvisionMode where
  | admittedSeed
  | reachableGenerator
  | openExternalProvision
  deriving Repr, DecidableEq, BEq

structure ProvisionEntry where
  mode : ProvisionMode
  description : String
  disposition : CurrentDisposition
  deriving Repr, DecidableEq, BEq

structure ProvisionWitness (entry : ProvisionEntry) where
  accepted : entry.disposition = .accepted
  descriptionNamed : entry.description ≠ ""

structure IndependenceEntry where
  independenceSensitive : Bool
  independentRootsCertified : Bool
  deriving Repr, DecidableEq, BEq

namespace IndependenceEntry

def Valid (entry : IndependenceEntry) : Prop :=
  entry.independenceSensitive = false ∨
    entry.independentRootsCertified = true

instance (entry : IndependenceEntry) : Decidable (Valid entry) := by
  unfold Valid
  infer_instance

end IndependenceEntry

structure IndependenceWitness (entry : IndependenceEntry) where
  valid : IndependenceEntry.Valid entry

structure BudgetEntry where
  resourceId : ResourceId
  allocation : Nat
  spend : Nat
  disposition : CurrentDisposition
  deriving Repr, DecidableEq, BEq

structure BudgetWitness (entry : BudgetEntry) where
  feasible : entry.spend ≤ entry.allocation
  accepted : entry.disposition = .accepted

inductive PaymentMode where
  | paid
  | certifiedZeroCost
  deriving Repr, DecidableEq, BEq

structure PaymentEntry where
  mode : PaymentMode
  price : PriceProfile
  budget : BudgetEntry
  deriving Repr, DecidableEq, BEq

namespace PaymentEntry

def Valid (entry : PaymentEntry) : Prop :=
  match entry.mode with
  | .paid =>
      entry.price ≠ PriceProfile.zero ∧
      0 < entry.budget.spend ∧
      entry.budget.spend ≤ entry.budget.allocation ∧
      entry.budget.disposition = .accepted
  | .certifiedZeroCost =>
      entry.price = PriceProfile.zero ∧
      entry.budget.spend = 0 ∧
      entry.budget.disposition = .accepted

instance (entry : PaymentEntry) : Decidable (Valid entry) := by
  rcases entry with ⟨mode, price, budget⟩
  cases mode
  · exact inferInstanceAs (Decidable (price ≠ PriceProfile.zero ∧ 0 < budget.spend ∧
      budget.spend ≤ budget.allocation ∧ budget.disposition = .accepted))
  · exact inferInstanceAs (Decidable (price = PriceProfile.zero ∧ budget.spend = 0 ∧
      budget.disposition = .accepted))

end PaymentEntry

structure PaymentWitness (entry : PaymentEntry) where
  valid : PaymentEntry.Valid entry

structure BridgeEntry where
  bridgeId : BridgeId
  sourcePackage : PackageId
  targetPackage : PackageId
  addedHypotheses : List String
  lostHypotheses : List String
  disposition : CurrentDisposition
  deriving Repr, DecidableEq, BEq

structure BridgeWitness (entry : BridgeEntry) where
  accepted : entry.disposition = .accepted

structure AuditEntry where
  auditId : AuditId
  subject : String
  sourceLocation : String
  disposition : CurrentDisposition
  deriving Repr, DecidableEq, BEq

structure AuditWitness (entry : AuditEntry) where
  accepted : entry.disposition = .accepted
  subjectNamed : entry.subject ≠ ""
  sourceLocated : entry.sourceLocation ≠ ""

structure AttributionEntry where
  executor : String
  observer : Option String
  observerCost : Nat
  hiddenExecutor : Bool
  deriving Repr, DecidableEq, BEq

structure AttributionWitness (entry : AttributionEntry) where
  executorNamed : entry.executor ≠ ""
  noHiddenExecutor : entry.hiddenExecutor = false
  observerAccounted : entry.observerCost = 0 ∨ ∃ name, entry.observer = some name

structure ResidualEntry where
  residualId : ResidualId
  subject : String
  disposition : CurrentDisposition
  deriving Repr, DecidableEq, BEq

namespace ResidualEntry

def WellFormed (entry : ResidualEntry) : Prop :=
  entry.subject ≠ ""

end ResidualEntry

structure ResidualWitness (entries : List ResidualEntry) where
  allStatused : ∀ entry, entry ∈ entries → ResidualEntry.WellFormed entry

structure NonclaimEntry where
  nonclaimId : NonclaimId
  statement : String
  deriving Repr, DecidableEq, BEq

namespace NonclaimEntry

def WellFormed (entry : NonclaimEntry) : Prop :=
  entry.statement ≠ ""

end NonclaimEntry

structure NonclaimWitness (entries : List NonclaimEntry) where
  allExplicit : ∀ entry, entry ∈ entries → NonclaimEntry.WellFormed entry

end BeforeBirds
