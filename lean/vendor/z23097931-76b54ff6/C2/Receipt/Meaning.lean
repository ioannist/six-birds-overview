import C2.Resources.Supply

/-! Independent same-network meanings before evidence. All data are indexed by
one actual Config, initial State, selected word and prior history. Probability
claims are mathematical conditional models, not source authentication. -/
namespace C2.Receipt
open C1 C1.Execution C1.FiniteLaw
open C2.Resources

inductive Slot where
 | execution | target | access | clock | delay | accounting | localFunding
 | workBudget | supplyBudget | policyCover | viability | selectedSafe
 | serviceContract | law | sampleSupport | history
 deriving DecidableEq, Fintype, Repr

structure DelaySpec where
  send : Nat
  receive : Nat
  low : Rat
  high : Rat

structure Task where
  config : C2.Config
  initial : C2.State
  inputs : List C2.Input
  prior : List C2.Event
  targetCommits : Option Nat
  workLimit : Option Nat
  supplyLimit : Option Nat
  clockGraph : Option (List (C2.Clocks.Edge (Fin 7)))
  delays : Option (List DelaySpec)
  initialSupport : List C2.Live
  policies : List C2.Policy
  rho : C2.Move → C2.Live → Law (Key → Option Nat)
  graphEvidenceAvailable : Bool
  model : Option (Law (List C2.Input))
  nativeSources : List Key

structure Packet where
  finish : C2.State
  events : List C2.Event
  journal : List C2.Event
  declaredSpent : Nat
  declaredSupply : Nat
  declaredWork : Nat
  evidence : Slot → Option Bool

 def actual (t : Task) := C2.run t.config t.initial t.inputs
 noncomputable def graph (t : Task) := C2.Control.actualSystem t.config t.rho
 noncomputable def inKernel (t : Task) (s : C2.Live) : Prop := C2.Control.kernel (graph t) s=true

 def accessKey : C1.Access.Record → Option Key
   | .blocked _ _ _ => none
   | .admitted q => if q.consulted then some q.key else none

 def queryKeys (e : C1.Protocol.Event 1 1) : List Key :=
   match e.native with
   | .controller a => a.query.toList.filterMap (fun q=>if q.consulted then some q.key else none)
   | .plant a => a.query.toList.filterMap (fun q=>if q.consulted then some q.key else none)
   | .forward a => a.records.filterMap accessKey
   | .backward a => a.records.filterMap accessKey

 def sourceWord (es : List C2.Event) : List Key :=
   es.flatMap (fun e=>e.result.native.flatMap queryKeys)
 def relativeSources (t : Task) (es : List C2.Event) : List Key :=
   (sourceWord es).filter (fun k=>decide (k∉t.nativeSources))

 theorem sourceWord_append (a b : List C2.Event) : sourceWord (a++b)=sourceWord a++sourceWord b := by simp [sourceWord]
 theorem relative_append (t : Task) (a b : List C2.Event) :
    relativeSources t (a++b)=relativeSources t a++relativeSources t b := by simp [relativeSources,sourceWord_append]

 def Recorded (t : Task) (p : Packet) : Prop :=
   C2.Recorded t.config t.initial t.inputs p.finish p.events ∧
   p.journal=t.prior++p.events ∧ p.declaredSpent=spentSum p.events ∧
   p.declaredSupply=supplySum p.events ∧ p.declaredWork=C2.workSum p.events

 theorem C2_T5_recorded_iff (t : Task) (p : Packet) : Recorded t p ↔
    actual t=(p.finish,p.events) ∧ p.journal=t.prior++p.events ∧
    p.declaredSpent=spentSum p.events ∧ p.declaredSupply=supplySum p.events ∧
    p.declaredWork=C2.workSum p.events := by
   simp only [Recorded,actual,C2.C2_T1_recorded_iff]

 theorem C2_T5_recorded_unique (t : Task) (p q : Packet)
    (hp:Recorded t p) (hq:Recorded t q) :
    p.finish=q.finish ∧ p.events=q.events ∧ p.journal=q.journal := by
   have h:=C2.C2_T1_recorded_unique t.config t.initial p.finish q.finish t.inputs p.events q.events hp.1 hq.1
   have hs:=congrArg Prod.fst h
   have he:=congrArg Prod.snd h
   have hs' : p.finish = q.finish := by simpa using hs
   have he' : p.events = q.events := by simpa using he
   exact ⟨hs',he',by rw [hp.2.1,hq.2.1,he']⟩

 def delayHolds (p : Packet) (d : DelaySpec) : Prop :=
   ∃ a b,p.events[d.send]?=some a ∧ p.events[d.receive]?=some b ∧
      d.send<d.receive ∧ d.low≤(b.before.tick:Rat)-a.before.tick ∧
      (b.before.tick:Rat)-a.before.tick≤d.high

 def selectedPath (t : Task) (p : Packet) : Prop :=
   inKernel t t.initial.live ∧ ∀ e,e∈p.events →
     e.input∈(graph t).moves e.before.live ∧
     e.after.live∈(graph t).post e.before.live e.input ∧ inKernel t e.after.live

 def modelRun (t : Task) (mu : Law (List C2.Input)) : Law (C2.State × List C2.Event) :=
   C1.FiniteLaw.map mu (fun is=>C2.run t.config t.initial is)

 def Meaning (t : Task) (p : Packet) : Slot → Prop
 | .execution => t.initial.live.fault=none ∧ p.finish.live.fault=none ∧ p.events.length=t.inputs.length
 | .target => ∃ n,t.targetCommits=some n ∧ p.finish.live.fault=none ∧ t.initial.completed+n≤p.finish.completed
 | .access => ∀ e,e∈p.events → ∀ b,e.result.policyInput=some b → e.before.live.last=some b
 | .clock => ∃ g,t.clockGraph=some g ∧ ∃ theta,C2.Clocks.Equations g theta
 | .delay => ∃ ds,t.delays=some ds ∧ ∀ d,d∈ds → delayHolds p d
 | .accounting => stock p.finish.live+p.declaredSpent=stock t.initial.live+p.declaredSupply
 | .localFunding => ∀ e,e∈p.events → e.after.live.fault=none → e.result.delta.spent=1
 | .workBudget => ∃ n,t.workLimit=some n ∧ p.declaredWork≤n
 | .supplyBudget => ∃ n,t.supplyLimit=some n ∧ p.declaredSupply≤n
 | .policyCover => ∀ q,q∈t.policies
 | .viability => t.initialSupport≠[] ∧ ∀ s,s∈t.initialSupport → inKernel t s
 | .selectedSafe => selectedPath t p
 | .serviceContract => t.initialSupport≠[] ∧
     (∀ s,s∈t.initialSupport → inKernel t s) ∧
     (∀ s u ms,C2.Control.Path (graph t) s ms u → inKernel t s →
       inKernel t u ∧ (graph t).safe u=true) ∧
     (∀ s u ms,C2.Scheduling.Unfinished t.config s ms u → ms.length<14)
 | .law => ∃ mu,t.model=some mu ∧ expect (modelRun t mu) (fun _=>1)=1
 | .sampleSupport => ∃ mu,t.model=some mu ∧ ∃ w,((p.finish,p.events),w)∈(modelRun t mu).atoms ∧ 0<w
 | .history => p.journal=t.prior++p.events

 def Enabled (t : Task) : Slot → Prop
 | .target => t.targetCommits.isSome=true
 | .clock => t.clockGraph.isSome=true
 | .delay => t.delays.isSome=true
 | .workBudget => t.workLimit.isSome=true
 | .supplyBudget => t.supplyLimit.isSome=true
 | .policyCover | .viability | .selectedSafe | .serviceContract => t.graphEvidenceAvailable=true
 | .law | .sampleSupport => t.model.isSome=true
 | _ => True

 theorem C2_T5_recorded_accounts (t : Task) (p : Packet) (h:Recorded t p) :
    Meaning t p .accounting ∧ Meaning t p .history := by
   have hr:actual t=(p.finish,p.events):=((C2_T5_recorded_iff t p).mp h).1
   have hb:=C2_T4_telescope t.config t.initial t.inputs
   change C2.run t.config t.initial t.inputs=(p.finish,p.events) at hr
   rw [hr] at hb
   exact ⟨by simpa [Meaning,h.2.2.1,h.2.2.2.1] using hb,h.2.1⟩

 theorem C2_T5_same_graph_policy (t : Task) (p : Packet)
    (h:Meaning t p .viability) : Meaning t p .serviceContract := by
   refine ⟨h.1,h.2,?_,?_⟩
   · intro s u ms path hs
     exact C2.Control.C2_T3_all_schedule_paths_safe (graph t) path hs
   · intro s u ms path
     exact C2.Scheduling.C2_T2_no_fourteen_unfinished t.config path

 theorem C2_T5_model_normalized (t : Task) (mu : Law (List C2.Input)) :
    expect (modelRun t mu) (fun _=>1)=1 := (modelRun t mu).normalized

end C2.Receipt
