import B2.Receipt
import B2.Reciprocity
import B2.Application

/-! The concrete same-witness adapter. A Construction computes its actual
Induce success, serialized table and loader. Task is derived from those objects,
not supplied with an assumed global adequacy equation. Raw certificate meanings
remain the unchanged Phase 1 definitions. -/
namespace B2.Birth
open Certificates Runtime

structure Construction (σ : Signature) (X : Type) where
  rawCarrier : FiniteCarrier X
  raw : System σ X
  nominal : Nat
  lens : X → Fin nominal
  gates : Induction.Gates raw lens
  coordinates : FiniteCarrier (Induction.Image lens)
  initial : X
  policy : Policy σ
  environment : Environment
  allowed : Allowed policy.allRequirements environment
  stored : (Reciprocity.bytes coordinates
    (Reciprocity.checkedInduction rawCarrier raw lens gates).system).length ≤ environment.storageBytes

def Construction.induced {σ X} (c : Construction σ X) : Induction.Descended c.raw c.lens :=
  Reciprocity.checkedInduction c.rawCarrier c.raw c.lens c.gates

def Construction.presentation {σ X} (c : Construction σ X) : Presentation σ :=
  Coordinates.presentation c.coordinates c.induced.system

def Construction.active {σ X} (c : Construction σ X) : Activation.Activated σ :=
  Reciprocity.activated c.coordinates c.induced.system (Induction.lift c.lens c.initial)
    c.policy c.environment c.allowed c.stored

theorem Construction.induce_eq {σ X} (c : Construction σ X) :
    Induction.induce c.rawCarrier c.raw c.lens = .success c.induced :=
  Reciprocity.checkedInduction_result c.rawCarrier c.raw c.lens c.gates

theorem Construction.loader_eq {σ X} (c : Construction σ X) :
    Activation.activate σ c.active.bytes .table c.policy c.environment (some c.active.initial.val) =
      .ok c.active := Reciprocity.activated_loader _ _ _ _ _ _ _

structure Context {σ X} (c : Construction σ X) where
  formation : FormationLanguage (Presentation σ)
  allowedFormation : SourceRef → Prop
  lawStates : List (Fin c.coordinates.size)
  claims : List (Formula σ)
  bridge : Application.ReadBridge σ c.coordinates.size

/-- Finite coordinates are the Phase 1 presentation. The nonidentity map from
the reached carrier to these coordinates remains explicitly stored in c. -/
def task {σ X} (c : Construction σ X) (k : Context c) :
    Task σ (Fin c.coordinates.size) (Fin k.bridge.inputs) Nat where
  presentation := c.presentation
  formation := k.formation
  allowedFormationSource := k.allowedFormation
  lawScope := fun x => x ∈ k.lawStates
  claims := fun p => p ∈ k.claims
  runtime := Reciprocity.operational c.active
  invariant := fun _ => True
  encode := fun x => some ⟨x,True.intro⟩
  decode := fun x => x.val
  initialSpec := some c.active.initial
  initialRuntime := some c.active.initial
  requiredPermissions := fun a => (c.policy.command a).permissions
  availablePermission := fun p => p ∈ c.environment.permissions
  requiredSources := fun a => (c.policy.command a).sources
  availableSource := fun s => s ∈ c.environment.sources
  inputScope := fun i => i ∈ k.bridge.scope
  inputState := fun i => some (k.bridge.state i)
  request := k.bridge.request
  extract := fun i x => some (((Reciprocity.operational c.active).read (k.bridge.observation i) x).val)
  target := fun i => (k.bridge.target i).val

/-- All raw realization clauses are DISCHARGED by the actual table compiler.
The theorem does not assume RawRealization as an evidence field. -/
theorem B2_T6_raw_realization {σ X} (c : Construction σ X) (k : Context c) :
    RawRealization (task c k) := by
  refine ⟨⟨c.active.initial,⟨c.active.initial,True.intro⟩,rfl,rfl,rfl⟩,?_,?_,?_,?_⟩
  · constructor
    · intro a p hp
      exact (c.policy.command_allowed c.environment c.allowed a).1 p hp
    · intro a s hs
      exact (c.policy.command_allowed c.environment c.allowed a).2 s hs
  · intro x
    exact ⟨⟨x,True.intro⟩,rfl,rfl⟩
  · intro a x
    have he : (task c k).runtime.step a x.val = (task c k).presentation.system.step a x.val :=
      Runtime.B2_T4_step c.presentation.system a x.val
    cases hs : (task c k).runtime.step a x.val with
    | none =>
      simpa only [LocalStepAgreement, hs] using he.symm.trans hs
    | some y =>
      simp only [LocalStepAgreement, hs]
      exact ⟨True.intro,he.symm.trans hs⟩
  · intro i x
    exact Runtime.B2_T4_read c.presentation.system i x.val

def validityTest {σ X} (c : Construction σ X) (k : Context c) : Bool :=
  (!k.lawStates.isEmpty) && k.lawStates.all (fun x => k.claims.all (eval c.presentation.system x))

theorem validityTest_correct {σ X} (c : Construction σ X) (k : Context c) :
    validityTest c k = true ↔ RawValidity (task c k) := by
  simp only [validityTest,Bool.and_eq_true,List.all_eq_true,eval_correct,RawValidity,task]
  constructor
  · rintro ⟨hne,h⟩
    refine ⟨?_,h⟩
    cases hs : k.lawStates with
    | nil => simp [hs] at hne
    | cons x xs => exact ⟨x,by simp [hs]⟩
  · rintro ⟨⟨x,hx⟩,h⟩
    refine ⟨?_,h⟩
    cases hs : k.lawStates with
    | nil => simp [hs] at hx
    | cons y ys => simp [hs]

/-- Actual nonempty query success implies the existing Phase 1 RawApplication.
It cannot certify a different request, target or initial state. -/
theorem B2_T6_raw_application {σ X} (c : Construction σ X) (k : Context c)
    (h : Application.Actual c.active.engine c.active.data.table c.policy c.environment k.bridge) :
    RawApplication (task c k) := by
  have hs := Application.actual_sound c.active.engine c.active.data.table c.policy c.environment k.bridge h
  refine ⟨hs.1,?_⟩
  intro i hi
  obtain ⟨y,hy,ht⟩ := hs.2 i hi
  exact ⟨k.bridge.state i,y,rfl,True.intro,hy,by
    simpa only [task, Reciprocity.operational] using congrArg (fun v => some v.val) ht⟩

/-- A concrete formation grammar records the raw carrier and the actual
Induce result. Its seed/source declarations are mathematical premises, never
external authenticity. Representation and activation are separate later fields. -/
def formationLanguage {σ X} (c : Construction σ X) (seedSource inductionSource : SourceRef) :
    FormationLanguage (Presentation σ) where
  seed := fun s p => s = seedSource ∧ p = Coordinates.presentation c.rawCarrier c.raw
  move := fun s p q => s = inductionSource ∧ p = Coordinates.presentation c.rawCarrier c.raw ∧
    q = c.presentation ∧ Induction.induce c.rawCarrier c.raw c.lens = .success c.induced

def formationTrace {σ X} (c : Construction σ X) (seedSource inductionSource : SourceRef) :
    FormationTrace (Presentation σ) :=
  .next (.start seedSource (Coordinates.presentation c.rawCarrier c.raw)) inductionSource c.presentation

theorem B2_T6_genesis {σ X} (c : Construction σ X) (s i : SourceRef) :
    ChecksFormation (formationLanguage c s i) (fun a => a = s ∨ a = i) (formationTrace c s i) ∧
    (formationTrace c s i).last = c.presentation := by
  simp [formationLanguage,formationTrace,ChecksFormation,FormationTrace.last,c.induce_eq]

/-- This finite view compares actual code, engine, permission/source lists,
policy (including repetitions), storage, initialization and submitted request.
The enclosing dependent type fixes the carrier/maps, law scope and target. -/
structure View (σ : Signature) (n : Nat) where
  bytes : List Nat
  engine : Engine
  permissions : List Nat
  sources : List SourceRef
  storage : Nat
  commandPolicy : List (List Nat × List SourceRef)
  observationPolicy : List (List Nat × List SourceRef)
  initial : Fin n
  word : List σ.Command
  budget : Nat
  deriving DecidableEq

def view {σ X} (c : Construction σ X) (w : List σ.Command) (b : Nat) : View σ c.coordinates.size :=
  ⟨c.active.bytes,c.active.engine,c.environment.permissions,c.environment.sources,c.environment.storageBytes,
   (List.finRange σ.commands).map (fun a => ((c.policy.command a).permissions,(c.policy.command a).sources)),
   (List.finRange σ.observations).map (fun i => ((c.policy.observation i).permissions,(c.policy.observation i).sources)),
   c.active.initial,w,b⟩

structure StepStamp where
  command : Nat
  before : Nat
  result : Option Nat
  cell : Option Nat
  heads : Nat
  permissions : List Nat
  sources : List SourceRef
  deriving DecidableEq

def stamp {σ n} (e : Runtime.Event σ n) : StepStamp :=
  ⟨e.command.val,e.before.val,e.result.map Fin.val,e.cell,e.heads,e.permissions,e.sources⟩

inductive AuditPayload (σ : Signature) (n : Nat) where
  | formation (bytes : List Nat)
  | reify (bytes : List Nat)
  | activate (actual : View σ n)
  | step (actual : StepStamp)
  | read (actual : StepStamp)
  | query (input : Nat) (word : List σ.Command) (state budget : Nat)
  deriving DecidableEq

abbrev AuditHistory (σ : Signature) (n : Nat) := List (History.Event (AuditPayload σ n))

def runHistory {σ n} (evaluator : SourceRef) (r : Runtime.Run σ n) : AuditHistory σ n :=
  r.trace.flatMap (fun e =>
    ⟨evaluator,.step (stamp e)⟩ :: e.sources.map (fun s => ⟨s,.step (stamp e)⟩))

def readHistory {σ n} (evaluator : SourceRef) (t : Stored.Table σ n) (policy : Policy σ)
    (env : Environment) (i : σ.Observation) (r : Runtime.Run σ n) : AuditHistory σ n :=
  match r.stop with
  | .done x => match Runtime.observe t policy env i x r.remaining with
    | .error _ => []
    | .ok probe =>
      let s : StepStamp := ⟨i.val,x.val,some probe.value.val,probe.cell,probe.heads,
        (policy.observation i).permissions,(policy.observation i).sources⟩
      ⟨evaluator,.read s⟩ :: (policy.observation i).sources.map (fun source => ⟨source,.read s⟩)
  | _ => []

structure Submission {σ X} (c : Construction σ X) (k : Context c) where
  actualView : View σ c.coordinates.size
  formation : FormationTrace (Presentation σ)
  execution : Runtime.Run σ c.coordinates.size
  application : Option (Application.Packet k.bridge)
  history : AuditHistory σ c.coordinates.size

def additions {σ X} (c : Construction σ X) (k : Context c) (w : List σ.Command) (b : Nat)
    (compiler evaluator : SourceRef) (p : Submission c k) : AuditHistory σ c.coordinates.size :=
  (History.formationEvents p.formation).map (fun e =>
    ⟨e.source,.formation (Stored.encode ⟨e.payload.states,Stored.tabulate e.payload.system⟩)⟩) ++
  [⟨compiler,.reify c.active.bytes⟩,⟨evaluator,.activate (view c w b)⟩] ++
  runHistory evaluator p.execution ++
  (match p.application with
  | none => []
  | some _ => k.bridge.scope.flatMap (fun i =>
      let r := Runtime.execute c.active.engine c.active.data.table c.policy c.environment
        (k.bridge.request i) (k.bridge.state i) (k.bridge.budget i)
      ⟨evaluator,.query i.val (k.bridge.request i) (k.bridge.state i).val (k.bridge.budget i)⟩ ::
      (runHistory evaluator r ++ readHistory evaluator c.active.data.table c.policy c.environment
        (k.bridge.observation i) r)))

/-- Trace correctness is about the supplied run; the canonical constructor
below supplies it from the actual executor. No existential route is used. -/
def Bound {σ X} (c : Construction σ X) (k : Context c) (w : List σ.Command) (b : Nat)
    (compiler evaluator : SourceRef) (old : AuditHistory σ c.coordinates.size) (p : Submission c k) : Prop :=
  p.actualView = view c w b ∧
  Runtime.Executes c.active.engine c.active.data.table c.policy c.environment w c.active.initial b p.execution ∧
  (∀ q, p.application = some q →
    Application.Bound c.active.engine c.active.data.table c.policy c.environment k.bridge q) ∧
  p.history = old ++ additions c k w b compiler evaluator p

def Meaning {σ X} (c : Construction σ X) (k : Context c)
    (old : AuditHistory σ c.coordinates.size) (p : Submission c k) : Receipt.Slot → Prop
  | .genesis => RawGenesis (task c k) ⟨p.formation⟩
  | .validity => RawValidity (task c k)
  | .realization => RawRealization (task c k)
  | .execution => ∃ x, p.execution.stop = .done x
  | .application => ∃ q, p.application = some q ∧ Application.AnswersTarget k.bridge q
  | .history => History.AppendOnly old p.history

/-- Build the submitted data first, then the history of exactly that data. -/
def produce {σ X} (c : Construction σ X) (k : Context c) (w : List σ.Command) (b : Nat)
    (compiler evaluator : SourceRef) (old : AuditHistory σ c.coordinates.size)
    (formation : FormationTrace (Presentation σ)) (withApplication : Bool) : Submission c k :=
  let p : Submission c k :=
    ⟨view c w b,formation,c.active.run w b,
      if withApplication then some (Application.produce c.active.engine c.active.data.table
        c.policy c.environment k.bridge) else none,[]⟩
  {p with history := old ++ additions c k w b compiler evaluator p}

/-- Binding of the actual constructor, including independent trace semantics. -/
theorem B2_T6_constructor {σ X} (c : Construction σ X) (k : Context c)
    (w : List σ.Command) (b : Nat) (compiler evaluator : SourceRef)
    (old : AuditHistory σ c.coordinates.size) (formation : FormationTrace (Presentation σ)) (app : Bool) :
    Bound c k w b compiler evaluator old (produce c k w b compiler evaluator old formation app) := by
  refine ⟨rfl,c.active.run_verified w b,?_,?_⟩
  · intro q hq
    cases app <;> simp only [produce,Bool.false_eq_true,if_false,Bool.true_eq,if_true] at hq
    · cases hq
    · have eq := Option.some.inj hq
      subst q
      exact Application.produce_bound _ _ _ _ _
  · rfl

/-- Validity, success, target application and history are consequences of the
bound SAME packet's supported coordinates, never of matching evidence labels. -/
theorem B2_T6_same_witness {σ X} (c : Construction σ X) (k : Context c)
    (w : List σ.Command) (b : Nat) (compiler evaluator : SourceRef)
    (old : AuditHistory σ c.coordinates.size) (p : Submission c k)
    (bound : Bound c k w b compiler evaluator old p) :
    (Meaning c k old p .execution →
      ∃ x, B2.run (task c k).runtime w c.active.initial = some x) ∧
    (Meaning c k old p .application → RawApplication (task c k)) ∧
    Meaning c k old p .history := by
  refine ⟨?_,?_,?_⟩
  · rintro ⟨x,hx⟩
    have hs := bound.2.1.semantic_sound (by simp [Stop.semantic,hx])
    exact ⟨x,by simpa [Stop.result,hx] using hs.symm⟩
  · rintro ⟨q,hq,ht⟩
    exact B2_T6_raw_application c k ((Application.packet_application _ _ _ _ _ q (bound.2.2.1 q hq)).mp ht)
  · exact ⟨additions c k w b compiler evaluator p,bound.2.2.2⟩

/-- A wrong byte stream, engine, environment or initialized request cannot
satisfy the binding gate, even when its separate run happens to succeed. -/
theorem view_substitution_rejected {σ X} (c : Construction σ X) (k : Context c)
    (w : List σ.Command) (b : Nat) (compiler evaluator : SourceRef)
    (old : AuditHistory σ c.coordinates.size) (p : Submission c k)
    (h : p.actualView ≠ view c w b) : ¬ Bound c k w b compiler evaluator old p :=
  fun hb => h hb.1

theorem missing_application {σ X} (c : Construction σ X) (k : Context c)
    (old : AuditHistory σ c.coordinates.size) (p : Submission c k)
    (h : p.application = none) : ¬ Meaning c k old p .application := by
  rintro ⟨q,hq,_⟩
  simp [h] at hq

/-- Previously proved local-to-language readback for this very Task. -/
theorem B2_T6_valid_laws {σ X} (c : Construction σ X) (k : Context c)
    (hv : RawValidity (task c k)) :
    (∃ x : {x : Fin c.coordinates.size // (task c k).invariant x},
      (task c k).lawScope ((task c k).decode x)) ∧
    (∀ x : {x : Fin c.coordinates.size // (task c k).invariant x},
      (task c k).lawScope ((task c k).decode x) →
      ∀ p, (task c k).claims p → Sat (task c k).runtime x.val p) :=
  RealizationReadback.raw_validity_transport (task c k) (B2_T6_raw_realization c k) hv

end B2.Birth
