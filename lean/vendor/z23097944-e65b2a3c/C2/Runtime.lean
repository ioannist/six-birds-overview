import C2.Core

/-! Full records carry unbounded clocks, gross work and journals. The deployed
policy takes none of those records. A selected input is a scheduling choice and
current source replies, never an externally chosen feedback command. -/
namespace C2
open C1 Execution

structure State where
  live : Live
  tick : Nat := 0
  work : Nat := 0
  spent : Nat := 0
  supplied : Nat := 0
  completed : Nat := 0

structure Input where
  move : Move
  answers : Key → Option Nat

structure Event where
  before : State
  input : Move
  after : State
  result : StepResult

 def advance (c : Config) (s : State) (i : Input) : State × Option Event :=
   if s.live.fault.isSome then (s,none)
   else
     let r:=stepAt c s.live i.move s.tick (fun k _=>i.answers k)
     let t:State:=⟨r.next,s.tick+1,s.work+r.delta.work,s.spent+r.delta.spent,
                    s.supplied+r.delta.supplied,s.completed+r.delta.completed⟩
     (t,some ⟨s,i.move,t,r⟩)

 def run (c : Config) : State → List Input → State × List Event
   | s,[] => (s,[])
   | s,i::is=>let a:=advance c s i
             let b:=run c a.1 is
             (b.1,a.2.toList++b.2)

/-- Declarative history relation: each event must carry this actual admitted
native computation. Full source-level adequacy is in the native C1 adapter and
independent executable C2 checker, not a theorem-name status. -/
inductive Recorded (c : Config) : State → List Input → State → List Event → Prop where
 | nil (s) : Recorded c s [] s []
 | step (s t u : State) (i : Input) (is : List Input) (e : Option Event) (es : List Event)
     (head : advance c s i=(t,e)) (tail : Recorded c t is u es) :
     Recorded c s (i::is) u (e.toList++es)

 theorem run_recorded (c : Config) (s : State) (is : List Input) :
    Recorded c s is (run c s is).1 (run c s is).2 := by
   induction is generalizing s with
   | nil=>exact .nil s
   | cons i is ih=>
     change Recorded c s (i::is) (run c (advance c s i).1 is).1
       ((advance c s i).2.toList++(run c (advance c s i).1 is).2)
     exact .step s (advance c s i).1 (run c (advance c s i).1 is).1 i is
       (advance c s i).2 (run c (advance c s i).1 is).2 rfl (ih (advance c s i).1)

 theorem C2_T1_recorded_iff (c : Config) (s t : State) (is : List Input) (es : List Event) :
    Recorded c s is t es ↔ run c s is=(t,es) := by
  constructor
  · intro h; induction h with
    | nil=>rfl
    | step s t u i is e es head tail ih=>simp [run,head,ih]
  · intro h
    have hr:=run_recorded c s is
    rw [h] at hr
    exact hr

 theorem C2_T1_recorded_unique (c : Config) (s a b : State) (is : List Input) (es fs : List Event)
    (ha:Recorded c s is a es) (hb:Recorded c s is b fs) : (a,es)=(b,fs) :=
   ((C2_T1_recorded_iff c s a is es).mp ha).symm.trans ((C2_T1_recorded_iff c s b is fs).mp hb)

 theorem C2_T1_run_append (c : Config) (s : State) (a b : List Input) :
    run c s (a++b)=let x:=run c s a; let y:=run c x.1 b; (y.1,x.2++y.2) := by
   induction a generalizing s with
   | nil=>rfl
   | cons i is ih=>simp [run,ih,List.append_assoc]

 theorem stopped_inert (c : Config) (s : State) (is : List Input) (h:s.live.fault.isSome=true) :
    run c s is=(s,[]) := by
   induction is with
   | nil=>rfl
   | cons i is ih=>simp [run,advance,h,ih]

 def workSum (es : List Event) : Nat := (es.map (fun e=>e.result.delta.work)).sum
 theorem workSum_append (xs ys : List Event) : workSum (xs++ys)=workSum xs+workSum ys := by simp [workSum]
 theorem advance_meter (c : Config) (s : State) (i : Input) :
    (advance c s i).1.work=s.work+workSum (advance c s i).2.toList := by
   unfold advance; split <;> simp [workSum]
 theorem C2_T1_actual_work (c : Config) (s : State) (is : List Input) :
    (run c s is).1.work=s.work+workSum (run c s is).2 := by
   induction is generalizing s with
   | nil=>simp [run,workSum]
   | cons i is ih=>simp only [run]; rw [ih,advance_meter,workSum_append]; omega

 theorem advance_clock (c : Config) (s : State) (i : Input) :
    (advance c s i).1.tick=s.tick+(advance c s i).2.toList.length := by
   unfold advance; split <;> simp
 theorem C2_T1_clock_count (c : Config) (s : State) (is : List Input) :
    (run c s is).1.tick=s.tick+(run c s is).2.length := by
   induction is generalizing s with
   | nil=>simp [run]
   | cons i is ih=>simp only [run]; rw [ih,advance_clock,List.length_append]; omega
 theorem C2_T1_event_bound (c : Config) (s : State) (is : List Input) :
    Nat.le (run c s is).2.length (List.length is) := by
   induction is generalizing s with
   | nil=>simp [run]
   | cons i is ih=>
     have h:=ih (advance c s i).1
     have ho:(advance c s i).2.toList.length≤1 := by cases (advance c s i).2 <;> simp
     simp only [run,List.length_append,List.length_cons]
     calc
       (advance c s i).2.toList.length + (run c (advance c s i).1 is).2.length ≤
           1 + is.length := Nat.add_le_add ho h
       _ = is.length + 1 := Nat.add_comm _ _
 theorem C2_T1_journal_append (c : Config) (s : State) (a b : List Input) (prior : List Event) :
    prior++(run c s (a++b)).2=(prior++(run c s a).2)++(run c (run c s a).1 b).2 := by
   rw [C2_T1_run_append]; simp [List.append_assoc]

 def liveRun (c : Config) : Live → List Input → Live
   | s,[]=>s
   | s,i::is=>liveRun c (selected c s i.move i.answers) is

 theorem C2_T1_project_step (c : Config) (s : State) (i : Input) :
    (advance c s i).1.live=selected c s.live i.move i.answers := by
   unfold advance
   split
   · rename_i h; simp [selected,C2_T1_no_call_after_stop c s.live i.move 0 _ h]
   · exact C2_T1_stationary_step c s.live i.move s.tick i.answers

 theorem C2_T1_finite_refinement (c : Config) (s : State) (is : List Input) :
    (run c s is).1.live=liveRun c s.live is := by
   induction is generalizing s with
   | nil=>rfl
   | cons i is ih=>simp only [run,liveRun,ih,C2_T1_project_step]

 theorem C2_T1_full_lifting (c : Config) (s : State) (is : List Input) (t : Live)
    (h:liveRun c s.live is=t) :
    ∃ final events,run c s is=(final,events) ∧ final.live=t := by
   exact ⟨(run c s is).1,(run c s is).2,rfl,(C2_T1_finite_refinement c s is).trans h⟩

structure Driven where
  final : State
  inputs : List Input
  events : List Event

/-- An actual finite prefix of the public scheduler; no command word is input. -/
 def drive (c : Config) (provider : Provider) : Nat → State → Driven
   | 0,s=>⟨s,[],[]⟩
   | n+1,s=>
     if s.live.fault.isSome then ⟨s,[],[]⟩
     else
       let i:Input:=⟨scheduledMove (schedulerView s.live),fun k=>provider k s.tick⟩
       let a:=advance c s i
       let b:=drive c provider n a.1
       ⟨b.final,i::b.inputs,a.2.toList++b.events⟩

 theorem C2_T1_generated_schedule_execution (c : Config) (p : Provider) (n : Nat) (s : State) :
    run c s (drive c p n s).inputs=((drive c p n s).final,(drive c p n s).events) := by
   induction n generalizing s with
   | zero=>rfl
   | succ n ih=>
     simp only [drive]
     split
     · rfl
     · simp only [run,ih]

structure Startup where
  initialNative : C1.Protocol.State 1 1
  seedExecution : C1.Protocol.Result 1 1
  final : State
  seed : Option (Fin 2)

 def «initialize» (c : Config) (cs : Fin 8) (ps : Fin 4) (seed : Option (Fin 2))
    (tick : Nat) (provider : Provider) : Startup :=
   let initial:=C1.Protocol.initialize (Native.config c.native) provider cs ps tick []
   let result:=match seed with
     | none=>(initial,[],none)
     | some r=>C1.Protocol.round (Native.config c.native) provider initial r
   let used:=Used.decode result.1.used
   let fault:=if initial.fault.isSome then some (Stop.network .initializationFailed)
     else if seed.isNone then some (.network .missingSeed)
     else if result.1.fault.isSome then some (.network .seedFailed)
     else if used.isNone then some (.network .invalidBoundary) else none
   let s:Live:=⟨result.1.controller,result.1.plant,result.1.forward,result.1.backward,result.2.2,
      none,none,false,.fund,false,none,none,used.getD .empty,Stocks.initial,fault⟩
   ⟨initial,result,⟨s,result.1.tick+1,result.1.work+1,0,15,0⟩,seed⟩

 theorem C2_T1_seed_is_actual_ack (c : Config) (cs : Fin 8) (ps : Fin 4)
    (seed : Option (Fin 2)) (t : Nat) (p : Provider) :
    («initialize» c cs ps seed t p).final.live.last=(«initialize» c cs ps seed t p).seedExecution.2.2 := rfl
 theorem C2_T1_startup_meter (c : Config) (cs : Fin 8) (ps : Fin 4)
    (seed : Option (Fin 2)) (t : Nat) (p : Provider) :
    («initialize» c cs ps seed t p).final.work=(«initialize» c cs ps seed t p).seedExecution.1.work+1 := rfl
 theorem C2_T1_missing_seed (c : Config) (cs : Fin 8) (ps : Fin 4) (t : Nat) (p : Provider)
    (h:(C1.Protocol.initialize (Native.config c.native) p cs ps t []).fault.isSome=false) :
    («initialize» c cs ps none t p).final.live.fault=some (.network .missingSeed) := by
   simp [«initialize»,h]

end C2
