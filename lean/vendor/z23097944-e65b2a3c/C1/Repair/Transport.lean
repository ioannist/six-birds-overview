import C1.Repair.Program

/-! Actual public code transmission through the inherited clean stored bridge.
The finite source package and receiver need explicit identities and role links.
No sender access to receiver-private values is passed into this program. -/
namespace C1.Repair
open C1 Execution Mediation BridgeExamples

structure Token where
  source : Nat
  destination : Nat
  package : Nat
  tokenId : Nat
  challengeClass : Nat
  role : Nat
  code : List Op
  deriving DecidableEq, Repr

structure SourcePackage where
  owner : Nat
  package : Nat
  role : Nat
  challengeClass : Nat
  emitted : Token
  routine : List Op
  deriving DecidableEq, Repr

def canonicalToken : Token := ⟨0,1,1,1,1,1,recipe⟩
def canonicalPackage : SourcePackage := ⟨0,1,1,1,canonicalToken,recipe⟩

def Linked (s : SourcePackage) (t : Token) (receiver cls role : Nat) : Prop :=
  s.emitted=t ∧ s.routine=t.code ∧ s.owner=t.source ∧ s.package=t.package ∧
  t.destination=receiver ∧ s.challengeClass=cls ∧ t.challengeClass=cls ∧
  s.role=role ∧ t.role=role ∧ t.source≠receiver
instance (s : SourcePackage) (t : Token) (receiver cls role : Nat) :
    Decidable (Linked s t receiver cls role) := by unfold Linked; infer_instance

def linkedCheck (s : SourcePackage) (t : Token) (receiver cls role : Nat) : Bool :=
  decide (Linked s t receiver cls role)

theorem C1_T6_link_check (s : SourcePackage) (t : Token) (receiver cls role : Nat) :
    linkedCheck s t receiver cls role=true ↔ Linked s t receiver cls role := by simp [linkedCheck]

theorem canonical_linked : Linked canonicalPackage canonicalToken 1 1 1 := by decide

structure WireResult where
  payload : Option (List Bool)
  tick : Nat
  work : Nat
  queries : List Access.Record

/-- The received Fin-2 value is decoded; the original source bit is not
substituted after invocation. No provider is needed by the deterministic row. -/
def transmit (tick : Nat) : List Bool → WireResult
  | [] => ⟨some [],tick,0,[]⟩
  | b::bs =>
    let r:=Mediation.invoke clean context [randomKey] 0 (bit (!b)) tick [] (fun _ _=>none)
    match r.value.2 with
    | .inl _ => ⟨none,tick+1,r.work,r.records⟩
    | .inr v =>
      let q:=transmit (tick+1) bs
      ⟨q.payload.map (decide (v.val=1)::·),q.tick,r.work+q.work,r.records++q.queries⟩

theorem clean_any_tick (tick : Nat) (b : Bool) :
    (Mediation.invoke clean context [randomKey] 0 (bit (!b)) tick [] (fun _ _=>none)).value=
      (0,Sum.inr (bit b)) := by cases b <;> rfl

theorem clean_no_query (tick : Nat) (b : Bool) :
    (Mediation.invoke clean context [randomKey] 0 (bit (!b)) tick [] (fun _ _=>none)).records=[] := by
  cases b <;> rfl

theorem C1_T6_actual_wire (tick : Nat) (bs : List Bool) :
    (transmit tick bs).payload=some bs ∧ (transmit tick bs).tick=tick+bs.length ∧
    (transmit tick bs).queries=[] := by
  induction bs generalizing tick with
  | nil => simp [transmit]
  | cons b bs ih =>
    have h:=ih (tick+1)
    rw [transmit, clean_any_tick]
    cases b <;>
      simp [bit, h, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] <;> rfl

/-- Initialization is actually called before sending the source package code. -/
def transmitRecipe (tick : Nat) (p : List Op) : WireResult :=
  let setup:=Mediation.start clean context [randomKey] (fun _ _=>none) tick []
  let r:=transmit setup.1.tick (encode p)
  {r with work:=setup.2.work+r.work,queries:=setup.2.records++r.queries}

theorem C1_T6_source_roundtrip (tick : Nat) (p : List Op) :
    ((transmitRecipe tick p).payload.bind decode)=some p := by
  have h: (transmit tick.succ (encode p)).payload=some (encode p):=(C1_T6_actual_wire _ _).1
  simpa [transmitRecipe,Mediation.start,clean,Access.eval,context,h] using C1_T6_decode_encode p

theorem C1_T6_source_no_private_reads (tick : Nat) (p : List Op) :
    (transmitRecipe tick p).queries=[] := by
  have h: (transmit tick.succ (encode p)).queries=[]:=(C1_T6_actual_wire _ _).2.2
  simpa [transmitRecipe,Mediation.start,clean,Access.eval,context] using h

def transmittedCode (tick : Nat) (t : Token) : Option (List Op) :=
  (transmitRecipe tick t.code).payload.bind decode

theorem transmittedCode_exact (tick : Nat) (t : Token) :
    transmittedCode tick t=some t.code := C1_T6_source_roundtrip tick t.code

/-- The actor receives the same public bytes for every receiver-private state.
This is a positive access construction, not an assumption of semantic privacy. -/
def senderWithReceiver (_receiverState : Private) (tick : Nat) (t : Token) := transmittedCode tick t

theorem C1_T6_sender_no_private_input (a b : Private) (tick : Nat) (t : Token) :
    senderWithReceiver a tick t=senderWithReceiver b tick t := rfl

end C1.Repair
