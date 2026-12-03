import C3.Generated.Phase1Data
import C2.Core
import C4.Examples.Codec
/-! Frozen C3 source remains authoritative. New C2 data is compared separately;
no theorem here imports a newer build report as a proof of the old graph. -/
namespace C4.Input
open C4.Examples.Codec

def encodeCode : Fin 3 → List Nat
 | 0=>[16,0] | 1=>[16,1] | 2=>[17,1]
def decodeCode : Fin 3 → List Nat
 | 0=>[32,0] | 1=>[32,1] | 2=>[33,1]

def commandResult (v : Fin 3) (b : Fin 2) : Option (List Nat) :=
  (run (encodeCode v) [b.val,0] 8 true true).output.bind
    (fun wire => (run (decodeCode v) wire 8 true true).output)

def bitResult (x : Option (List Nat)) : Option (Fin 2) :=
  x.bind (fun values => match values with
    | [b,0]=>if h:b<2 then some ⟨b,h⟩ else none
    | _=>none)

theorem C4_T1_command_readback (v : Fin 3) (b : Fin 2) :
    bitResult (commandResult v b)=some b := by
  fin_cases v <;> fin_cases b <;> decide

/-- The returned bit is passed to the submitted consumer, not replaced by b. -/
def invoke {X : Type} (v : Fin 3) (b : Fin 2) (consumer : Fin 2 → X) : Option X :=
  (bitResult (commandResult v b)).map consumer

theorem C4_T2_actual_consumer {X : Type} (v : Fin 3) (b : Fin 2) (consumer : Fin 2 → X) :
    invoke v b consumer=some (consumer b) := by
  simp [invoke,C4_T1_command_readback]

def replaceMessage (s : C2.Live) (bit : Fin 2) : C2.Live :=
  {s with outgoing:=s.outgoing.map (fun msg=>{msg with bit:=bit})}

theorem original_message (s : C2.Live) (msg : C2.ForwardSlot) (h : s.outgoing=some msg) :
    replaceMessage s msg.bit=s := by
  have hm : ({msg with bit:=msg.bit} : C2.ForwardSlot)=msg := rfl
  simp only [replaceMessage,h,Option.map_some,hm]
  cases s
  simp_all

theorem C4_T2_native_command_context (v : Fin 3) (c : C2.Config) (s : C2.Live)
    (msg : C2.ForwardSlot) (hs : s.outgoing=some msg)
    (answers : C1.Execution.Key → Option Nat) :
    invoke v msg.bit (fun b=>C2.selected c (replaceMessage s b) .serve answers)=
      some (C2.selected c s .serve answers) := by
  rw [C4_T2_actual_consumer,original_message s msg hs]

/-- This is C3's actual audit map. It grants no extra controller input. -/
theorem C4_T1_inherited_whole_readback (s : C2.Live) :
    C3.Boundary.Views.rawDecode (C3.Input.C2.whole s)=C3.Input.C2.fields s :=
  C3.Input.C2.C3_T1_native_view_readback s

theorem C4_T1_inherited_scope_count : C3.Generated.Phase1Data.nativeStates.length=944 :=
  C3.Generated.Phase1Data.C3_T1_generated_state_count

end C4.Input
