import C1.Receipt.History
import C1.Protocol.FiniteLaw

/-! Same-task raw meanings BEFORE evidence. Source fixtures are finite data.
Laws are conditional finite experiments at the supplied initialized boundary.
The model does not authenticate its source distribution or physical occurrence. -/
namespace C1.Receipt
open C1 Execution Protocol FiniteLaw

abbrev Fixture := List (Key × Nat × Option Nat)

def fixtureProvider (f : Fixture) (k : Key) (t : Nat) : Option Nat :=
  match f.find? (fun x => decide (x.1=k ∧ x.2.1=t)) with
  | none => none
  | some x => x.2.2

structure Seed where
  controller : Fin 8
  plant : Fin 4
  tick : Nat
  used : List Key

structure Task (nf mf nb mb : Nat) where
  config : Protocol.Config nf mf nb mb
  start : Protocol.State nf nb
  word : List (Fin 2)
  fixture : Fixture
  seed : Option Seed := none
  prior : List (Protocol.Event nf nb) := []
  native : List Key := []
  target : Option (List (Fin 2)) := none
  workBudget : Option Nat := none
  law : Option (FiniteLaw.Law Fixture) := none
  threshold : Option Rat := none

def Task.actual (t : Task nf mf nb mb) :=
  Protocol.run t.config (fixtureProvider t.fixture) t.start t.word

def Task.initialized (t : Task nf mf nb mb) : Prop :=
  match t.seed with
  | none => True
  | some a => t.start=Protocol.«initialize» t.config (fixtureProvider t.fixture)
      a.controller a.plant a.tick a.used

abbrev Outcome (nf nb : Nat) := Protocol.State nf nb × List (Protocol.Event nf nb)

def experiment (t : Task nf mf nb mb) (μ : FiniteLaw.Law Fixture) : FiniteLaw.Law (Outcome nf nb) :=
  FiniteLaw.map μ (fun f => Protocol.run t.config (fixtureProvider f) t.start t.word)

def acknowledgments (es : List (Protocol.Event nf nb)) : List (Fin 2) :=
  es.filterMap (fun e => if e.phase=.ack then e.output else none)

def reaches (target : Option (List (Fin 2))) (a : Outcome nf nb) : Prop :=
  ∃ bs, target=some bs ∧ a.1.fault=none ∧ acknowledgments a.2=bs

noncomputable def eventChance (t : Task nf mf nb mb) (μ : FiniteLaw.Law Fixture) : Rat := by
  classical
  exact FiniteLaw.expect (experiment t μ) (fun a => if reaches t.target a then 1 else 0)

inductive Slot where
  | execution | target | interpretation | access | budget | history
  | statedLaw | sampleCompatible | conditionalContract
  deriving DecidableEq, Repr, Fintype

structure Packet (nf nb : Nat) where
  finish : Protocol.State nf nb
  events : List (Protocol.Event nf nb)
  history : List (Protocol.Event nf nb)
  sources : List Key
  relativeSources : List Key
  work : Nat
  law : Option (FiniteLaw.Law (Outcome nf nb))
  evidence : Slot → Option Bool

def Recorded (t : Task nf mf nb mb) (p : Packet nf nb) : Prop :=
  t.initialized ∧ Protocol.JudgedWord t.config (fixtureProvider t.fixture) t.start t.word (p.finish,p.events)

/-- Last-observation interpretation does not identify it with the requested bit.
This separately typed guarantee applies to the actual successful acknowledgment. -/
def Interpreted (p : Packet nf nb) : Prop :=
  (∃ e∈p.events,e.phase=.ack ∧ e.output.isSome=true) ∧
  ∀ e∈p.events, e.phase=.ack → e.output.isSome=true →
    ∃ a∈p.events, a.phase=.plant ∧ a.output=e.output ∧ a.after.tick≤e.before.tick ∧
      ∀ b∈p.events,b.phase=.plant → b.after.tick≤e.before.tick → b.after.tick≤a.after.tick

noncomputable def Meaning (t : Task nf mf nb mb) (p : Packet nf nb) : Slot → Prop
  | .execution => t.start.fault=none ∧ p.finish.fault=none ∧
      p.finish.completed=t.start.completed+t.word.length
  | .target => reaches t.target (p.finish,p.events)
  | .interpretation => Interpreted p
  | .access => ∀ e∈p.events, bridgeCompliant t.config e
  | .budget => ∃ b, t.workBudget=some b ∧ p.work≤b
  | .history => p.history=t.prior++p.events
  | .statedLaw => ∃ μ, t.law=some μ ∧ p.law=some (experiment t μ)
  | .sampleCompatible => ∃ μ f w, t.law=some μ ∧ (f,w)∈μ.atoms ∧ 0<w ∧
      Protocol.run t.config (fixtureProvider f) t.start t.word=(p.finish,p.events)
  | .conditionalContract => ∃ μ q, t.law=some μ ∧ t.threshold=some q ∧
      t.target.isSome=true ∧ q≤eventChance t μ

def Available (t : Task nf mf nb mb) (p : Packet nf nb) : Slot → Prop
  | .target => t.target.isSome=true
  | .budget => t.workBudget.isSome=true
  | .statedLaw | .sampleCompatible => t.law.isSome=true ∧ p.law.isSome=true
  | .conditionalContract => t.law.isSome=true ∧ p.law.isSome=true ∧
      t.threshold.isSome=true ∧ t.target.isSome=true
  | _ => True

noncomputable def Truthful (t : Task nf mf nb mb) (p : Packet nf nb) : Prop :=
  ∀ s b, p.evidence s=some b → Available t p s ∧ (b=true ↔ Meaning t p s)

noncomputable def Bound (t : Task nf mf nb mb) (p : Packet nf nb) : Prop :=
  Recorded t p ∧ p.history=t.prior++p.events ∧ p.sources=sourceWord p.events ∧
  p.relativeSources=relativeWord t.native p.events ∧ p.work=Protocol.workSum p.events ∧
  (∀ ν, p.law=some ν → ∃ μ,t.law=some μ ∧ ν=experiment t μ) ∧ Truthful t p

theorem C1_T5_recorded_iff (t : Task nf mf nb mb) (p : Packet nf nb) :
    Recorded t p ↔ t.initialized ∧ t.actual=(p.finish,p.events) := by
  simp only [Recorded,Task.actual,Protocol.C1_T4_judged_word]

theorem C1_T5_recorded_unique (t : Task nf mf nb mb) (p q : Packet nf nb)
    (hp : Recorded t p) (hq : Recorded t q) : (p.finish,p.events)=(q.finish,q.events) := by
  have ep := ((C1_T5_recorded_iff t p).mp hp).2
  have eq := ((C1_T5_recorded_iff t q).mp hq).2
  exact ep.symm.trans eq

theorem C1_T5_bound_meter (t : Task nf mf nb mb) (p : Packet nf nb) (h : Bound t p) :
    p.finish.work=t.start.work+p.work := by
  have a: t.actual=(p.finish,p.events):=((C1_T5_recorded_iff t p).mp h.1).2
  have m:=Protocol.C1_T4_run_meter t.config (fixtureProvider t.fixture) t.start t.word
  change t.actual.1.work=t.start.work+Protocol.workSum t.actual.2 at m
  rw [a] at m
  simpa [h.2.2.2.2.1] using m

/-- Positive source probability and successful execution are independent tests. -/
theorem C1_T5_history_of_bound (t : Task nf mf nb mb) (p : Packet nf nb) (h : Bound t p) :
    p.history=t.prior++p.events := h.2.1

end C1.Receipt
