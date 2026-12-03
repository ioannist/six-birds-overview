import EffectiveReceipts.Effective.WitnessChecker

/-! Source selection is data. Effectivity is a separate program-backed hypothesis
in Receipt.Enumeration. An origin declaration does not authenticate the source. -/
namespace EffectiveReceipts.Receipt
open OracleCode Effective

structure SourceRef where
  sourceId : Nat
  version : Nat
  deriving DecidableEq, Repr

def SourceRef.key (s : SourceRef) : Nat := Nat.pair s.sourceId s.version

def SourceRef.ofKey (k : Nat) : SourceRef :=
  ⟨(Nat.unpair k).1,(Nat.unpair k).2⟩

@[simp] theorem SourceRef.ofKey_key (s : SourceRef) : SourceRef.ofKey s.key=s := by
  cases s; simp [SourceRef.ofKey,SourceRef.key]

@[simp] theorem SourceRef.key_ofKey (k : Nat) : (SourceRef.ofKey k).key=k :=
  Nat.pair_unpair k

inductive OriginRole where
  | seed | rule | oracle | apparatus | policy
  deriving DecidableEq, Repr

structure Origin where
  role : OriginRole
  source : SourceRef
  deriving DecidableEq, Repr

/-- Primary origin is compulsory, including at a rule with no premises.
Additional origins may repeat and may include named oracle/apparatus support. -/
structure OriginBundle where
  primary : SourceRef
  additional : List Origin
  deriving DecidableEq, Repr

structure Scope where
  packageId : Nat
  oracleScope : Nat
  evaluatorSource : SourceRef
  policySource : SourceRef
  /-- Admitted in the base package, not erased from the complete origin ledger. -/
  nativeSources : Finset SourceRef
  deriving DecidableEq

structure NodeEvent where
  packageId : Nat
  oracleScope : Nat
  subject : Nat
  isRule : Bool
  ruleId : Nat
  witnessId : Nat
  orderedPremises : List Nat
  origins : List Origin
  deriving DecidableEq, Repr

/-- Sound witness families; completeness is a separate gate. -/
structure WitnessSystem (G : RuleSystem Nat) (B : Set Nat) where
  Seed : Nat → Type
  Rule : Finset Nat → Nat → Type
  seedSound : ∀ {r}, Seed r → r∈B
  ruleSound : ∀ {F r}, Rule F r → G F r

structure WitnessComplete {G B} (W : WitnessSystem G B) : Prop where
  seeds : ∀ r, r∈B → Nonempty (W.Seed r)
  rules : ∀ F r, G F r → Nonempty (W.Rule F r)

/-- Positive bounded computations are the actual Phase-2 witness objects. -/
def indexedWitnessSystem (A : Oracle) (g b : Nat) :
    WitnessSystem (presentedRules false A g) (domain A b) where
  Seed r := {fuel : Nat // succeeds A b r fuel=true}
  Rule F r := {fuel : Nat // succeeds A g (Nat.pair (Encoding.finiteSetCode F) r) fuel=true}
  seedSound w := succeeds_sound w.property
  ruleSound w := succeeds_sound w.property

theorem indexedWitnessComplete (A : Oracle) (g b : Nat) :
    WitnessComplete (indexedWitnessSystem A g b) := by
  constructor
  · intro r h; obtain ⟨t,ht⟩ := succeeds_complete h; exact ⟨⟨t,ht⟩⟩
  · intro F r h; obtain ⟨t,ht⟩ := succeeds_complete h; exact ⟨⟨t,ht⟩⟩

structure SourcingPolicy {G B} (W : WitnessSystem G B) where
  scope : Scope
  seedId : ∀ {r}, W.Seed r → Nat
  ruleId : ∀ {F r}, W.Rule F r → Nat
  ruleWitnessId : ∀ {F r}, W.Rule F r → Nat
  seedOrigins : ∀ {r}, W.Seed r → OriginBundle
  ruleOrigins : ∀ {F r}, W.Rule F r → OriginBundle

def fixedOrigins (S : Scope) : List Origin :=
  [⟨.apparatus,S.evaluatorSource⟩,⟨.policy,S.policySource⟩]

def SourcingPolicy.seedEvent {G B W} (P : @SourcingPolicy G B W)
    (r : Nat) (w : W.Seed r) : NodeEvent :=
  ⟨P.scope.packageId,P.scope.oracleScope,r,false,0,P.seedId w,[],
    ⟨.seed,(P.seedOrigins w).primary⟩ ::
      ((P.seedOrigins w).additional ++ fixedOrigins P.scope)⟩

def SourcingPolicy.ruleEvent {G B W} (P : @SourcingPolicy G B W)
    (F : Finset Nat) (r : Nat) (w : W.Rule F r) (order : List {x // x∈F}) : NodeEvent :=
  ⟨P.scope.packageId,P.scope.oracleScope,r,true,P.ruleId w,P.ruleWitnessId w,
    order.map Subtype.val,
    ⟨.rule,(P.ruleOrigins w).primary⟩ ::
      ((P.ruleOrigins w).additional ++ fixedOrigins P.scope)⟩

@[simp] theorem seed_subject {G B W} (P : @SourcingPolicy G B W) (r) (w : W.Seed r) :
    (P.seedEvent r w).subject=r := rfl
@[simp] theorem rule_subject {G B W} (P : @SourcingPolicy G B W) (F r) (w : W.Rule F r) (o) :
    (P.ruleEvent F r w o).subject=r := rfl

theorem nullary_origin_retained {G B W} (P : @SourcingPolicy G B W)
    (r) (w : W.Rule ∅ r) :
    (⟨.rule,(P.ruleOrigins w).primary⟩ : Origin)∈(P.ruleEvent ∅ r w []).origins := by
  simp [SourcingPolicy.ruleEvent]
end EffectiveReceipts.Receipt
