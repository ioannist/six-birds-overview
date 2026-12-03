import B2.Receipt.Pipeline

/-! Executable finite binding and coordinate checkers. The only external
checker parameter concerns the declared formation grammar; its relation is
not assumed decidable for arbitrary Prop-valued grammars. Canonical genesis
is constructed by Birth.B2_T6_genesis, and may use Receipt.proofTest. -/
namespace B2.Runtime

deriving instance DecidableEq for Event
deriving instance DecidableEq for Stop
deriving instance DecidableEq for Run

theorem Executes.eq_execute {σ n engine t p env w x b r}
    (h : @Executes σ n engine t p env w x b r) :
    r = execute engine t p env w x b := by
  induction h with
  | nil => rfl
  | budget a w x b hc => simp [execute,hc]
  | denied a w x b issue hc hp => simp [execute,Nat.not_lt.mpr hc,hp]
  | undefined a w x b hc hp hu => simp [execute,Nat.not_lt.mpr hc,hp,hu]
  | step a w x y b r hc hp hy tail ih => simp [execute,Nat.not_lt.mpr hc,hp,hy,ih]

theorem executes_iff_eq {σ n} (engine : Engine) (t : Stored.Table σ n) (p : Policy σ)
    (env : Environment) (w : List σ.Command) (x : Fin n) (b : Nat) (r : Run σ n) :
    Executes engine t p env w x b r ↔ r = execute engine t p env w x b :=
  ⟨Executes.eq_execute,fun h => h.symm ▸ B2_T4_execution _ _ _ _ _ _ _⟩

end B2.Runtime
namespace B2.History
deriving instance DecidableEq for Event
end B2.History
namespace B2.Birth
open Receipt

instance answersTargetDecidable {σ n} (B : Application.ReadBridge σ n) (q : Application.Packet B) :
    Decidable (Application.AnswersTarget B q) := by
  unfold Application.AnswersTarget
  infer_instance

instance applicationBoundDecidable {σ n} (engine : Runtime.Engine) (t : Stored.Table σ n)
    (p : Runtime.Policy σ) (env : Runtime.Environment) (B : Application.ReadBridge σ n)
    (q : Application.Packet B) : Decidable (Application.Bound engine t p env B q) := by
  unfold Application.Bound
  infer_instance

def appBinding {σ X} (c : Construction σ X) (k : Context c) (p : Submission c k) : Prop :=
  match p.application with
  | none => True
  | some q => Application.Bound c.active.engine c.active.data.table c.policy c.environment k.bridge q

instance appBindingDecidable {σ X} (c : Construction σ X) (k : Context c) (p : Submission c k) :
    Decidable (appBinding c k p) := by unfold appBinding; split <;> infer_instance

theorem appBinding_iff {σ X} (c : Construction σ X) (k : Context c) (p : Submission c k) :
    appBinding c k p ↔ ∀ q, p.application = some q →
      Application.Bound c.active.engine c.active.data.table c.policy c.environment k.bridge q := by
  cases h : p.application <;> simp [appBinding,h]

def bindingTest {σ X} (c : Construction σ X) (k : Context c) (w : List σ.Command) (b : Nat)
    (compiler evaluator : Certificates.SourceRef) (old : AuditHistory σ c.coordinates.size)
    (p : Submission c k) : CheckedTest (Bound c k w b compiler evaluator old p) where
  value := decide (p.actualView = view c w b ∧ p.execution = c.active.run w b ∧
    appBinding c k p ∧ p.history = old ++ additions c k w b compiler evaluator p)
  correct := by
    simp only [decide_eq_true_eq,Bound,Runtime.executes_iff_eq,appBinding_iff,Activation.Activated.run]
    rfl

def applicationTest {σ X} (c : Construction σ X) (k : Context c)
    (old : AuditHistory σ c.coordinates.size) (p : Submission c k) :
    CheckedTest (Meaning c k old p .application) where
  value := match p.application with
    | none => false
    | some q => decide (Application.AnswersTarget k.bridge q)
  correct := by cases h : p.application <;> simp [Meaning,h]

/-- All non-formation tests are generated from finite data or the proved
construction; missing evidence is controlled separately from their truth. -/
def coordinateTest {σ X} (c : Construction σ X) (k : Context c)
    (w : List σ.Command) (b : Nat) (compiler evaluator : Certificates.SourceRef)
    (old : AuditHistory σ c.coordinates.size) (p : Submission c k)
    (hb : Bound c k w b compiler evaluator old p)
    (genesis : CheckedTest (Meaning c k old p .genesis)) :
    (s : Slot) → CheckedTest (Meaning c k old p s)
  | .genesis => genesis
  | .validity => ⟨validityTest c k,validityTest_correct c k⟩
  | .realization => proofTest (B2_T6_raw_realization c k)
  | .execution => decidableTest (∃ x, p.execution.stop = .done x)
  | .application => applicationTest c k old p
  | .history => proofTest (B2_T6_same_witness c k w b compiler evaluator old p hb).2.2

/-- Optional evidence cannot be manufactured by an availability switch.
A supplied switch can suppress evidence, but cannot fill an absent packet. -/
def packetAvailability {σ X} {c : Construction σ X} {k : Context c}
    (p : Submission c k) (available : Slot → Bool) : Slot → Bool
  | .application => available .application && p.application.isSome
  | s => available s

@[simp] theorem absent_application_unavailable {σ X} {c : Construction σ X} {k : Context c}
    (p : Submission c k) (available : Slot → Bool) (h : p.application = none) :
    packetAvailability p available .application = false := by
  simp [packetAvailability,h]

/-- The full constructor checks binding first. It never normalizes a forged
trace or a different code/environment into a supported birth certificate. -/
def normalizeBirth {σ X} (c : Construction σ X) (k : Context c)
    (w : List σ.Command) (b : Nat) (compiler evaluator : Certificates.SourceRef)
    (old : AuditHistory σ c.coordinates.size) (p : Submission c k) (available : Slot → Bool)
    (genesis : CheckedTest (Meaning c k old p .genesis)) :
    Result (Bound c k w b compiler evaluator old p) (Meaning c k old p) :=
  match (bindingTest c k w b compiler evaluator old p).decision with
  | .isFalse h => .rejected h
  | .isTrue h => .accepted h (fun s => inspect (Meaning c k old p s) (packetAvailability p available s)
      (coordinateTest c k w b compiler evaluator old p h genesis s).decision)

theorem B2_T6_normalize {σ X} (c : Construction σ X) (k : Context c)
    (w : List σ.Command) (b : Nat) (compiler evaluator : Certificates.SourceRef)
    (old : AuditHistory σ c.coordinates.size) (p : Submission c k) (available : Slot → Bool)
    (genesis : CheckedTest (Meaning c k old p .genesis)) (requested : List Slot) :
    (normalizeBirth c k w b compiler evaluator old p available genesis).Meets requested ↔
      RawMeets (Bound c k w b compiler evaluator old p) (Meaning c k old p) (packetAvailability p available) requested := by
  unfold normalizeBirth
  cases (bindingTest c k w b compiler evaluator old p).decision with
  | isFalse h => simp [Result.Meets,RawMeets,h]
  | isTrue h => simp [Result.Meets,RawMeets,h,inspect_supported]


/-- The main finite construction needs no postulated genesis checker. Its
formation grammar and actual trace give the proof used by this executable test.
For a different user-supplied grammar, that grammar needs its own checked test. -/
def canonicalContext {σ X} (c : Construction σ X) (seed induction : Certificates.SourceRef)
    (lawStates : List (Fin c.coordinates.size)) (claims : List (Formula σ))
    (bridge : Application.ReadBridge σ c.coordinates.size) : Context c :=
  ⟨formationLanguage c seed induction,(fun s => s = seed ∨ s = induction),lawStates,claims,bridge⟩

def canonicalGenesisTest {σ X} (c : Construction σ X) (seed induction : Certificates.SourceRef)
    (lawStates : List (Fin c.coordinates.size)) (claims : List (Formula σ))
    (bridge : Application.ReadBridge σ c.coordinates.size) (w : List σ.Command) (b : Nat)
    (compiler evaluator : Certificates.SourceRef) (old : AuditHistory σ c.coordinates.size) (app : Bool) :
    CheckedTest (Meaning c (canonicalContext c seed induction lawStates claims bridge) old
      (produce c (canonicalContext c seed induction lawStates claims bridge) w b compiler evaluator old
        (formationTrace c seed induction) app) .genesis) :=
  proofTest (by
    change Certificates.ChecksFormation (formationLanguage c seed induction)
      (fun s => s = seed ∨ s = induction) (formationTrace c seed induction) ∧
      (formationTrace c seed induction).last = c.presentation
    exact B2_T6_genesis c seed induction)

end B2.Birth
