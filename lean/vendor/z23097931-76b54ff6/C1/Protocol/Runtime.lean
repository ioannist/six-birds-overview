import C1.LocalTrace
import C1.Examples.Mediators
import C1.Examples.ControllerPlant

/-! Actual five-stage invocation. The router owns the product boundary but passes
only named messages to the other component. Native private state stays local.
Clocks/source use are threaded, not reset. History is a returned event list.
This is sequential scheduling, not a C2 feedback construction. -/
namespace C1.Protocol
open C1 Execution

inductive Phase where
  | encode | forward | plant | backward | ack
  deriving DecidableEq, Repr, Fintype

abbrev Failure := Phase × Mediation.BridgeFault

structure Config (nf mf nb mb : Nat) where
  forward : Mediation.Stored nf 2 mf 2
  backward : Mediation.Stored nb 2 mb 2
  controllerContext : Context
  plantContext : Context
  forwardContext : Context
  backwardContext : Context
  forwardAllowed : List Key
  backwardAllowed : List Key
  controllerKey : Key
  plantKey : Key

structure State (nf nb : Nat) where
  controller : Option (Fin 8)
  plant : Option (Fin 4)
  forward : Option (Fin nf)
  backward : Option (Fin nb)
  tick : Nat := 0
  used : List Key := []
  fault : Option Failure := none
  work : Nat := 0
  completed : Nat := 0

inductive Native (nf nb : Nat) where
  | controller (e : Local.Event 8 4 4)
  | plant (e : Local.Event 4 2 2)
  | forward (e : Mediation.Event nf 2 2)
  | backward (e : Mediation.Event nb 2 2)

structure Event (nf nb : Nat) where
  phase : Phase
  input : Fin 2
  before : State nf nb
  after : State nf nb
  native : Native nf nb
  output : Option (Fin 2)
  work : Nat

abbrev Result (nf nb : Nat) := State nf nb × List (Event nf nb) × Option (Fin 2)

/-- Tag-checked public port interpretation. No use of the requested target. -/
def controllerPort (ack : Bool) (v : Value 8 4) : Except Mediation.BridgeFault (Fin 2) :=
  match v with
  | .inl f => .error (.node f)
  | .inr (_,o) =>
    if ack then
      if h : 2 ≤ o.val then .ok ⟨o.val-2,by have ho:=o.isLt; omega⟩
      else .error .badInput
    else if h : o.val<2 then .ok ⟨o.val,h⟩ else .error .badInput

def taggedInput (ack : Bool) (i : Fin 2) : Fin 4 :=
  ⟨i.val+(if ack then 2 else 0),by have hi:=i.isLt; cases ack <;> simp <;> omega⟩

def plantPort (v : Value 4 2) : Except Mediation.BridgeFault (Fin 2) :=
  match v with | .inl f=>.error (.node f) | .inr (_,o)=>.ok o

def out (v : Except Mediation.BridgeFault (Fin 2)) : Option (Fin 2) :=
  match v with | .error _=>none | .ok o=>some o

def stoppedAt (ph : Phase) (v : Except Mediation.BridgeFault (Fin 2)) : Option Failure :=
  match v with | .error f=>some (ph,f) | .ok _=>none

/-- The no-event branch below is unreachable from the supplied ready local
session. Retaining it makes the function total without a hidden inhabitant. -/
def controllerCall (c : Config nf mf nb mb) (p : Provider) (s : State nf nb)
    (i : Fin 2) (ack : Bool) : Result nf nb :=
  let ph:=if ack then Phase.ack else Phase.encode
  let a:=Local.step Laboratory.controllerCode c.controllerContext c.controllerKey
      ⟨s.controller,s.tick,s.used,none⟩ (taggedInput ack i) p
  match a.2 with
  | none => (s,[],none)
  | some e =>
    let v:=controllerPort ack e.value
    let t : State nf nb := {s with
      controller := a.1.state
      tick := a.1.tick
      used := a.1.used
      work := s.work+e.work
      fault := stoppedAt ph v
      completed := s.completed+(if ack && (out v).isSome then 1 else 0)}
    (t,[⟨ph,i,s,t,.controller e,out v,e.work⟩],out v)

def plantCall (c : Config nf mf nb mb) (p : Provider) (s : State nf nb)
    (i : Fin 2) : Result nf nb :=
  let a:=Local.step Laboratory.plantCode c.plantContext c.plantKey
      ⟨s.plant,s.tick,s.used,none⟩ i p
  match a.2 with
  | none => (s,[],none)
  | some e =>
    let v:=plantPort e.value
    let t : State nf nb := {s with
      plant := a.1.state
      tick := a.1.tick
      used := a.1.used
      work := s.work+e.work
      fault := stoppedAt .plant v}
    (t,[⟨.plant,i,s,t,.plant e,out v,e.work⟩],out v)

def forwardCall (c : Config nf mf nb mb) (p : Provider) (s : State nf nb)
    (i : Fin 2) : Result nf nb :=
  let a:=Mediation.step c.forward c.forwardContext c.forwardAllowed p
      ⟨s.forward,s.tick,s.used,none⟩ i
  match a.2 with
  | none => (s,[],none)
  | some e =>
    let v:=match e.result with | .inl f=>Except.error f | .inr o=>Except.ok o
    let t : State nf nb := {s with
      forward := a.1.memory
      tick := a.1.tick
      used := a.1.used
      work := s.work+e.work
      fault := stoppedAt .forward v}
    (t,[⟨.forward,i,s,t,.forward e,out v,e.work⟩],out v)

def backwardCall (c : Config nf mf nb mb) (p : Provider) (s : State nf nb)
    (i : Fin 2) : Result nf nb :=
  let a:=Mediation.step c.backward c.backwardContext c.backwardAllowed p
      ⟨s.backward,s.tick,s.used,none⟩ i
  match a.2 with
  | none => (s,[],none)
  | some e =>
    let v:=match e.result with | .inl f=>Except.error f | .inr o=>Except.ok o
    let t : State nf nb := {s with
      backward := a.1.memory
      tick := a.1.tick
      used := a.1.used
      work := s.work+e.work
      fault := stoppedAt .backward v}
    (t,[⟨.backward,i,s,t,.backward e,out v,e.work⟩],out v)

def call (c : Config nf mf nb mb) (p : Provider) (s : State nf nb)
    (ph : Phase) (i : Fin 2) : Result nf nb :=
  if s.fault.isSome then (s,[],none) else
  match ph with
  | .encode=>controllerCall c p s i false
  | .forward=>forwardCall c p s i
  | .plant=>plantCall c p s i
  | .backward=>backwardCall c p s i
  | .ack=>controllerCall c p s i true

/-- Each next input is the actual preceding output. -/
def sequence (c : Config nf mf nb mb) (p : Provider) :
    State nf nb → List Phase → Fin 2 → Result nf nb
  | s,[],i => (s,[],if s.fault.isSome then none else some i)
  | s,ph::phs,i =>
    let a:=call c p s ph i
    match a.2.2 with
    | none => a
    | some o => let b:=sequence c p a.1 phs o
                (b.1,a.2.1++b.2.1,b.2.2)

def stages : List Phase := [.encode,.forward,.plant,.backward,.ack]
def round (c : Config nf mf nb mb) (p : Provider) (s : State nf nb) (r : Fin 2) :=
  sequence c p s stages r

def run (c : Config nf mf nb mb) (p : Provider) :
    State nf nb → List (Fin 2) → State nf nb × List (Event nf nb)
  | s,[] => (s,[])
  | s,r::rs => let a:=round c p s r
               let b:=run c p a.1 rs
               (b.1,a.2.1++b.2)

 theorem C1_T4_run_append (c : Config nf mf nb mb) (p : Provider)
    (s : State nf nb) (a b : List (Fin 2)) :
    run c p s (a++b)=let l:=run c p s a; let r:=run c p l.1 b; (r.1,l.2++r.2) := by
  induction a generalizing s with
  | nil=>rfl
  | cons u us ih=>simp [run,ih,List.append_assoc]

 theorem C1_T4_stopped_call (c : Config nf mf nb mb) (p : Provider)
    (s : State nf nb) (f : Failure) (h:s.fault=some f) (ph : Phase) (u : Fin 2) :
    call c p s ph u=(s,[],none) := by simp [call,h]

 theorem C1_T4_stopped_sequence (c : Config nf mf nb mb) (p : Provider)
    (s : State nf nb) (f : Failure) (h:s.fault=some f) (phs : List Phase) (u : Fin 2) :
    sequence c p s phs u=(s,[],none) := by
  cases phs <;> simp [sequence,call,h]

 theorem C1_T4_stopped_run (c : Config nf mf nb mb) (p : Provider)
    (s : State nf nb) (f : Failure) (h:s.fault=some f) (rs : List (Fin 2)) :
    run c p s rs=(s,[]) := by
  induction rs with
  | nil=>rfl
  | cons u us ih=>simp [run,round,C1_T4_stopped_sequence c p s f h,ih]

 def workSum (es : List (Event nf nb)) : Nat := (es.map Event.work).sum

 theorem workSum_append (a b : List (Event nf nb)) :
    workSum (a++b)=workSum a+workSum b := by simp [workSum]

 theorem call_actual_meter (c : Config nf mf nb mb) (p : Provider)
    (s : State nf nb) (ph : Phase) (i : Fin 2) :
    (call c p s ph i).1.work=s.work+workSum (call c p s ph i).2.1 := by
  unfold call
  split
  · simp [workSum]
  · cases ph <;> simp only [controllerCall,forwardCall,plantCall,backwardCall]
    all_goals split <;> simp [workSum]

 theorem sequence_actual_meter (c : Config nf mf nb mb) (p : Provider)
    (s : State nf nb) (phs : List Phase) (i : Fin 2) :
    (sequence c p s phs i).1.work=s.work+workSum (sequence c p s phs i).2.1 := by
  induction phs generalizing s i with
  | nil=>simp [sequence,workSum]
  | cons ph ps ih=>
    have ha:=call_actual_meter c p s ph i
    simp only [sequence]
    split
    · exact ha
    · rw [ih,workSum_append,ha,Nat.add_assoc]

 theorem C1_T4_run_meter (c : Config nf mf nb mb) (p : Provider)
    (s : State nf nb) (rs : List (Fin 2)) :
    (run c p s rs).1.work=s.work+workSum (run c p s rs).2 := by
  induction rs generalizing s with
  | nil=>simp [run,workSum]
  | cons r rs ih=>
    simp only [run, round]
    rw [ih,workSum_append,sequence_actual_meter c p s stages r,Nat.add_assoc]

/-- Actual two-mediator setup; every intermediate clock and account is used. -/
def «initialize» (c : Config nf mf nb mb) (p : Provider) (cs : Fin 8) (ps : Fin 4)
    (tick : Nat) (used : List Key) : State nf nb :=
  let f:=Mediation.start c.forward c.forwardContext c.forwardAllowed p tick used
  let base : State nf nb:=⟨some cs,some ps,f.1.memory,none,f.1.tick,f.1.used,
    f.1.stopped.map (fun e=>(.forward,e)),f.2.work,0⟩
  match f.1.stopped with
  | some _=>base
  | none=>let b:=Mediation.start c.backward c.backwardContext c.backwardAllowed p f.1.tick f.1.used
          {base with
            backward := b.1.memory
            tick := b.1.tick
            used := b.1.used
            fault := b.1.stopped.map (fun e=>(.backward,e))
            work := base.work+b.2.work}

end C1.Protocol
