import C4.Generated.Phase3Data
import C4.Generated.Phase2Data
import C4.Generated.Native2
import C4.History.Rollback
import C4.History.Communication
import C4.Receipt.Core
import C4.Flatten.Core

/-! Selected typed certificate for the ACTUAL host episode. Each primitive
checker receives fields read from one indexed snapshot pair. A separately valid
builder, deployment and native row cannot be substituted without satisfying
these links. Extra rich JSON diagnostics have the explicit schema boundary in
the dossier; this is not an arbitrary Python/parser-refinement theorem. -/
namespace C4.Receipt.Concrete
open C4.Builder
abbrev RB := C4.History.Rollback.State

structure Snapshot where
 nativeIndex : Fin 944
 nativeRecord : List Nat
 control : C4.Deployment.Control
 a : Work
 b : Work
 walletA : Nat
 walletB : Nat
 hostMode : Nat
 publication : Option (List Nat)
 peerA : Option (List Nat)
 peerB : Option (List Nat)
 source : List Nat
 programA : List Nat
 programB : List Nat
 mask : Fin 2
 rightsA : Rights
 rightsB : Rights
 indexA : Nat
 indexB : Nat
 rollback : RB
 work : List Nat
 reserves : List Nat
 deriving DecidableEq,Repr

def Snapshot.Bound (s:Snapshot) : Prop :=
 s.work.length=9 ∧ s.reserves.length=11 ∧
 s.work[0]?=s.nativeRecord[1]? ∧ s.work[1]?=some s.control.work ∧
 s.work[3]?=some s.a.work ∧ s.work[4]?=some s.b.work ∧
 s.work[8]?=some s.rollback.work ∧
 s.reserves[0]?=some s.control.procedures ∧ s.reserves[1]?=some s.control.validations ∧
 s.reserves[3]?=some s.a.quota ∧ s.reserves[4]?=some s.a.tests ∧
 s.reserves[5]?=some s.b.quota ∧ s.reserves[6]?=some s.b.tests ∧
 s.reserves[7]?=some s.walletA ∧ s.reserves[8]?=some s.walletB ∧
 s.reserves[9]?=some s.rollback.credits ∧ s.reserves[10]?=some s.rollback.tests
instance (s:Snapshot) : Decidable s.Bound := by unfold Snapshot.Bound;infer_instance

/-- Every raw typed field used by one of the selected primitive laws is a
projection of the same current snapshot. The before/after link is indexed by
its occurrence, not chosen afresh to suit each assertion. -/
structure BaseEvent where
 before : Snapshot
 after : Snapshot
 command : Nat
 ticket : Fin 4
 admitted : Bool
 fault : Option String
 workDelta : List Nat
 debit : List Nat
 deriving DecidableEq,Repr

 def BaseEvent.Accounts (e:BaseEvent) : Prop :=
  e.before.work.length=9 ∧ e.after.work.length=9 ∧ e.workDelta.length=9 ∧
  e.before.reserves.length=11 ∧ e.after.reserves.length=11 ∧ e.debit.length=11 ∧
  (∀ i:Fin 9,e.after.work[i.val]?=(e.before.work[i.val]?).map (fun n=>n+e.workDelta[i.val]!)) ∧
  (∀ i:Fin 11,e.before.reserves[i.val]?=(e.after.reserves[i.val]?).map (fun n=>n+e.debit[i.val]!))
 instance (e:BaseEvent) : Decidable e.Accounts := by unfold BaseEvent.Accounts;infer_instance

 def BaseEvent.Builder (e:BaseEvent) (role:Role) : Prop :=
  let before:=if role=.A then e.before.a else e.before.b
  let after:=if role=.A then e.after.a else e.after.b
  let program:=if role=.A then e.before.programA else e.before.programB
  let index:=if role=.A then e.before.indexA else e.before.indexB
  let peer:=if role=.A then e.before.peerA else e.before.peerB
  let rights:=if role=.A then e.before.rightsA else e.before.rightsB
  let mask:=if role=.A then (0:Fin 2) else e.before.mask
  index<program.length ∧
  C4.Builder.step role before program[index]! peer mask rights=⟨after,e.admitted,e.fault⟩ ∧
  e.before.nativeIndex=e.after.nativeIndex ∧ e.before.nativeRecord=e.after.nativeRecord ∧
  e.before.control=e.after.control ∧
  (if role=.A then e.before.b=e.after.b ∧ e.after.indexA=e.before.indexA+1
   else e.before.a=e.after.a ∧ e.after.indexB=e.before.indexB+1)
 instance (e:BaseEvent) (r:Role) : Decidable (e.Builder r) := by
  unfold BaseEvent.Builder;infer_instance

 def BaseEvent.Deployment (e:BaseEvent) (cmd:Nat) (quiet permitted engine:Bool)
     (code:Option (List Nat)) : Prop :=
   let z:=C4.Deployment.step e.before.control cmd quiet permitted engine code
   z.next=e.after.control ∧ z.admitted=e.admitted ∧ z.error=none ∧ e.fault=none ∧
   e.before.nativeIndex=e.after.nativeIndex ∧ e.before.nativeRecord=e.after.nativeRecord ∧
   e.before.a=e.after.a ∧ e.before.b=e.after.b ∧
   (cmd=2 → code=e.before.a.committed) ∧ (cmd=3 → code=e.before.b.committed)
 instance (e:BaseEvent) (cmd:Nat) (q p n:Bool) (c) : Decidable (e.Deployment cmd q p n c) := by
  unfold BaseEvent.Deployment;infer_instance

 def BaseEvent.Native (e:BaseEvent) (move:Fin 2) : Prop :=
   let source:=C4.Generated.Native2.state e.before.nativeIndex
   let target:=C4.Generated.Native2.state e.after.nativeIndex
   let cmd:=if move=0 then C2.Move.serve else C2.Move.wait
   C2.allowed (C2.schedulerView source) cmd=true ∧
   C2.selected C4.Generated.Native2.config source cmd (C4.Generated.Native2.answer e.ticket)=target ∧
   e.before.a=e.after.a ∧ e.before.b=e.after.b ∧
   e.before.control=e.after.control ∧ e.admitted=true ∧ e.fault=none
 instance (e:BaseEvent) (m:Fin 2) : Decidable (e.Native m) := by
   unfold BaseEvent.Native;infer_instance

 def BaseEvent.Rollback (e:BaseEvent) (cmd:Nat) (quiet:Bool)
    (r:C4.History.Rollback.Rights) : Prop :=
  C4.History.Rollback.step e.before.rollback cmd quiet r=⟨e.after.rollback,e.admitted,e.fault⟩ ∧
  e.before.nativeIndex=e.after.nativeIndex ∧ e.before.nativeRecord=e.after.nativeRecord ∧
  e.before.a=e.after.a ∧ e.before.b=e.after.b ∧
  e.before.rollback.activeA=e.before.control.activeA ∧
  e.before.rollback.activeB=e.before.control.activeB ∧
  e.after.rollback.activeA=e.after.control.activeA ∧
  e.after.rollback.activeB=e.after.control.activeB
 instance (e:BaseEvent) (cmd:Nat) (q:Bool) (r) : Decidable (e.Rollback cmd q r) := by
  unfold BaseEvent.Rollback;infer_instance

/-- Copy/receive events include actual returned source data rather than assumed
preinstalled results. Bit-transfer work and source-byte equations are checked
in their separately indexed codec row certificate. -/
 def BaseEvent.Publication (e:BaseEvent) : Prop :=
  e.after.publication=some (e.before.source.map id) ∧
  e.before.nativeIndex=e.after.nativeIndex ∧ e.before.nativeRecord=e.after.nativeRecord ∧
  e.before.control=e.after.control ∧ e.before.a=e.after.a ∧ e.before.b=e.after.b ∧
  e.admitted=true ∧ e.fault=none
 instance (e:BaseEvent) : Decidable e.Publication := by unfold BaseEvent.Publication;infer_instance

 def BaseEvent.Transfer (e:BaseEvent) (forward:Bool) (bytes:List Nat) : Prop :=
  (if forward then e.before.publication=some bytes ∧ e.after.peerB=some bytes
   else e.before.b.table=some bytes ∧ e.after.peerA=some bytes) ∧
  (if forward then C4.History.Communication.send bytes e.before.walletA e.before.walletB
   else C4.History.Communication.send bytes e.before.walletB e.before.walletA)=
   ⟨some bytes,(if forward then e.after.walletA else e.after.walletB),
    (if forward then e.after.walletB else e.after.walletA),4*8*(bytes.length+1),4*8*(bytes.length+1)⟩ ∧
  e.workDelta[6]?=some (4*8*(bytes.length+1)) ∧ e.workDelta[7]?=some (4*8*(bytes.length+1)) ∧
  C4.Builder.Channel.decodeFrames (C4.Builder.Channel.frames bytes)=some bytes ∧
  e.before.walletA=e.after.walletA+8*(bytes.length+1) ∧
  e.before.walletB=e.after.walletB+8*(bytes.length+1) ∧
  e.before.nativeIndex=e.after.nativeIndex ∧ e.before.nativeRecord=e.after.nativeRecord ∧
  e.before.control=e.after.control ∧ e.before.a=e.after.a ∧ e.before.b=e.after.b ∧
  e.admitted=true ∧ e.fault=none
 instance (e:BaseEvent) (f:Bool) (b) : Decidable (e.Transfer f b) := by
  unfold BaseEvent.Transfer;infer_instance

inductive Primitive where
 | builder (role:Role)
 | deployment (cmd:Nat) (quiet permitted engine:Bool) (code:Option (List Nat))
 | native (move:Fin 2)
 | rollback (cmd:Nat) (quiet:Bool) (rights:C4.History.Rollback.Rights)
 | publication
 | transfer (forward:Bool) (bytes:List Nat)
 deriving DecidableEq,Repr

 def NativeMeaning (e:BaseEvent) : Primitive→Prop
 | .builder r=>e.Builder r
 | .deployment c q p n b=>e.Deployment c q p n b
 | .native m=>e.Native m
 | .rollback c q r=>e.Rollback c q r
 | .publication=>e.Publication
 | .transfer f b=>e.Transfer f b
 instance (e:BaseEvent) (p:Primitive) : Decidable (NativeMeaning e p) := by
  cases p <;> unfold NativeMeaning <;> infer_instance

def CommandMatches (e:BaseEvent):Primitive→Prop
 | .builder .A=>e.command=14
 | .builder .B=>e.command=12
 | .deployment cmd _ _ _ _=>cmd<8 ∧ e.command=cmd
 | .native m=>e.command=(if m=0 then 8 else 9)
 | .rollback cmd _ _=>cmd<5 ∧ e.command=15+cmd
 | .publication=>e.command=10
 | .transfer f _=>e.command=(if f then 11 else 13)
instance (e:BaseEvent) (p:Primitive) : Decidable (CommandMatches e p) := by
 cases p <;> unfold CommandMatches
 · rename_i role
   cases role <;> infer_instance
 all_goals infer_instance

def FixedSubject (e:BaseEvent):Prop:=
 e.before.source=e.after.source ∧ e.before.programA=e.after.programA ∧
 e.before.programB=e.after.programB ∧ e.before.mask=e.after.mask ∧
 e.before.rightsA=e.after.rightsA ∧ e.before.rightsB=e.after.rightsB ∧
 e.before.rollback.oldA=e.after.rollback.oldA ∧ e.before.rollback.oldB=e.after.rollback.oldB
instance (e:BaseEvent) : Decidable (FixedSubject e) := by unfold FixedSubject;infer_instance

def HostMode (e:BaseEvent):Primitive→Prop
 | .builder role=>
   let m:=if role=.A then 5 else 3
   let n:=if role=.A then e.before.indexA else e.before.indexB
   let p:=if role=.A then e.before.programA else e.before.programB
   e.before.hostMode=m ∧
    e.after.hostMode=(if e.fault.isSome then m else if n+1=p.length then (if role=.A then 6 else 4)else m)
 | .deployment cmd _ _ _ _=>
   (if cmd<2 then e.before.hostMode=0 ∨ e.before.hostMode=8
    else e.before.hostMode=6 ∨ e.before.hostMode=7) ∧
   e.after.hostMode=(if e.fault.isSome then e.before.hostMode else
      if cmd=1 then 1 else if cmd=7 then 8 else if 2≤cmd then 7 else e.before.hostMode)
 | .native _=>(e.before.hostMode=0 ∨ e.before.hostMode=8) ∧ e.after.hostMode=e.before.hostMode
 | .publication=>e.before.hostMode=1 ∧ e.after.hostMode=2
 | .transfer f _=>e.before.hostMode=(if f then 2 else 4) ∧ e.after.hostMode=(if f then 3 else 5)
 | .rollback cmd _ _=>e.before.hostMode=(if cmd=0 then 8 else 9) ∧
    e.after.hostMode=(if e.fault.isSome then e.before.hostMode else if cmd=4 then 0 else 9)
instance (e:BaseEvent) (p:Primitive) : Decidable (HostMode e p) := by
 cases p <;> unfold HostMode <;> infer_instance

structure CheckedEvent where
 event : BaseEvent
 primitive : Primitive
 deriving DecidableEq,Repr
 def CheckedEvent.Correct (row:CheckedEvent) : Prop :=
 row.event.before.Bound ∧ row.event.after.Bound ∧ row.event.Accounts ∧ NativeMeaning row.event row.primitive ∧
 FixedSubject row.event ∧ CommandMatches row.event row.primitive ∧ HostMode row.event row.primitive
 instance (r:CheckedEvent) : Decidable r.Correct := by unfold CheckedEvent.Correct;infer_instance

 def word (xs:List CheckedEvent) : List (C4.History.Event Snapshot Nat) :=
 xs.map (fun e=>⟨e.event.before,e.event.after,e.event.command⟩)
 def Corresponds (start finish:Snapshot) (xs:List CheckedEvent) : Prop :=
 (∀ r∈xs,r.Correct) ∧ C4.History.Chain start (word xs) finish
 instance (s t:Snapshot) (xs:List CheckedEvent) : Decidable (Corresponds s t xs) := by
  unfold Corresponds word
  infer_instance

 def check (s t:Snapshot) (xs:List CheckedEvent) : Bool := decide (Corresponds s t xs)
 theorem C4_T5_concrete_checker (s t:Snapshot) (xs:List CheckedEvent) :
    check s t xs=true ↔ Corresponds s t xs := by simp [check]

 theorem C4_T5_same_snapshot_primitive (s t:Snapshot) (xs:List CheckedEvent)
    (h:check s t xs=true) (r:CheckedEvent) (hr:r∈xs) :
    NativeMeaning r.event r.primitive ∧ r.event.Accounts := by
  have all:=((C4_T5_concrete_checker s t xs).mp h).1 r hr
  exact ⟨all.2.2.2.1,all.2.2.1⟩

 theorem C4_T5_actual_episode_telescope (s t:Snapshot) (xs:List CheckedEvent)
    (h:check s t xs=true) (value:Snapshot→Int) :
    ((word xs).map (C4.History.change value)).sum=value t-value s :=
  C4.History.C4_T5_telescope value (word xs) s t (((C4_T5_concrete_checker s t xs).mp h).2)

end C4.Receipt.Concrete
