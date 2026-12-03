import B2.Language

/-! Raw meanings for the later four-certificate atlas. These are independently
interpreted obligations, not a normalizer or a construction of an interpreter.
A source/formation predicate is relative to supplied mathematical data; it does
not authenticate external history. No pairwise-independence theorem is assumed. -/
namespace B2.Certificates

structure SourceRef where
  source : Nat
  version : Nat
  deriving DecidableEq, Repr

structure FormationLanguage (P : Type) where
  seed : SourceRef → P → Prop
  move : SourceRef → P → P → Prop

inductive FormationTrace (P : Type) where
  | start (source : SourceRef) (artifact : P)
  | next (prior : FormationTrace P) (source : SourceRef) (artifact : P)

def FormationTrace.last {P : Type} : FormationTrace P → P
  | .start _ p => p
  | .next _ _ p => p

def ChecksFormation {P : Type} (G : FormationLanguage P) (allowed : SourceRef → Prop) :
    FormationTrace P → Prop
  | .start s p => allowed s ∧ G.seed s p
  | .next t s p => ChecksFormation G allowed t ∧ allowed s ∧ G.move s t.last p

/-- One fixed comparison task. Code/loader objects are added as refinements in
Phase 2; no claim about their existence follows from this semantic interface.
The candidate encoder is partial: successful realization proves its totality.
The optional initial states allow representation/validity questions even where
there is no inhabitant or no submitted initial state. -/
structure Task (σ : Signature) (C Input Output : Type) where
  presentation : Presentation σ
  formation : FormationLanguage (Presentation σ)
  allowedFormationSource : SourceRef → Prop
  lawScope : Fin presentation.states → Prop
  claims : Formula σ → Prop
  runtime : System σ C
  invariant : C → Prop
  encode : Fin presentation.states → Option {c : C // invariant c}
  decode : {c : C // invariant c} → Fin presentation.states
  initialSpec : Option (Fin presentation.states)
  initialRuntime : Option C
  requiredPermissions : σ.Command → List Nat
  availablePermission : Nat → Prop
  requiredSources : σ.Command → List SourceRef
  availableSource : SourceRef → Prop
  inputScope : Input → Prop
  inputState : Input → Option C
  request : Input → List σ.Command
  extract : Input → C → Option Output
  target : Input → Output

structure Packet {σ : Signature} {C Input Output : Type} (T : Task σ C Input Output) where
  trace : FormationTrace (Presentation σ)

def RawGenesis {σ : Signature} {C Input Output : Type} (T : Task σ C Input Output)
    (p : Packet T) : Prop :=
  ChecksFormation T.formation T.allowedFormationSource p.trace ∧
  p.trace.last = T.presentation

/-- Nonvacuous semantic validity on the declared state scope, not runtime success. -/
def RawValidity {σ : Signature} {C Input Output : Type} (T : Task σ C Input Output) : Prop :=
  (∃ x, T.lawScope x) ∧
  ∀ x, T.lawScope x → ∀ p, T.claims p → Sat T.presentation.system x p

def PermissionSourceOK {σ : Signature} {C Input Output : Type}
    (T : Task σ C Input Output) : Prop :=
  (∀ a p, p ∈ T.requiredPermissions a → T.availablePermission p) ∧
  (∀ a s, s ∈ T.requiredSources a → T.availableSource s)

/-- Each successful raw transition must remain in the invariant; a legitimate
undefined operation must match undefinedness in the specification. -/
def LocalStepAgreement {σ : Signature} {C Input Output : Type}
    (T : Task σ C Input Output) (a : σ.Command) (c : {c : C // T.invariant c}) : Prop :=
  match T.runtime.step a c.val with
  | none => T.presentation.system.step a (T.decode c) = none
  | some c' => ∃ h : T.invariant c',
      T.presentation.system.step a (T.decode c) = some (T.decode ⟨c', h⟩)

/-- Faithful initialized mathematical realization, relative to the stated
permission/source lists. Resource-limited execution is a separate Phase 2 gate. -/
def RawRealization {σ : Signature} {C Input Output : Type} (T : Task σ C Input Output) : Prop :=
  (∃ x c, T.initialSpec = some x ∧ T.encode x = some c ∧
    T.initialRuntime = some c.val) ∧
  PermissionSourceOK T ∧
  (∀ x, ∃ c, T.encode x = some c ∧ T.decode c = x) ∧
  (∀ a c, LocalStepAgreement T a c) ∧
  (∀ i (c : {c : C // T.invariant c}),
    T.runtime.read i c.val = T.presentation.system.read i (T.decode c))

/-- Application is exact agreement via the given input/word/output bridge on
its nonempty scope. The actual submitted word must succeed; reachability of
some other word cannot satisfy this definition. No physical truth is inferred. -/
def RawApplication {σ : Signature} {C Input Output : Type} (T : Task σ C Input Output) : Prop :=
  (∃ i, T.inputScope i) ∧
  ∀ i, T.inputScope i → ∃ c d,
    T.inputState i = some c ∧ T.invariant c ∧
    run T.runtime (T.request i) c = some d ∧
    T.extract i d = some (T.target i)

end B2.Certificates
