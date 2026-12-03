import C4.Deployment.Invariant
import C3.Generated.Phase1Data
namespace C4.Generated.Native2
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open C2

def config : C2.Config := ⟨{},C2.complement,true,true,true⟩
def answer (ticket : Fin 4) (k : C1.Execution.Key) : Option Nat :=
 if k=C1.Protocol.Refinement.plantKey then some ticket.val else some 0

def state (i : Fin 944) : C2.Live :=
 C3.Generated.Phase1Data.nativeStates.get ⟨i.val,by
   rw [C3.Generated.Phase1Data.C3_T1_generated_state_count]
   exact i.isLt⟩
structure Row where
 source : Fin 944
 move : Fin 2
 ticket : Fin 4
 target : Fin 944
 deriving DecidableEq,Repr

def drainRank (s : C2.Live) : Nat :=
 if s.phase=.fund then 0 else 2*(7-C3.Input.C2.phaseCode s.phase)-C3.Input.C2.bitCode s.gap

def Row.Correct (r : Row) : Prop :=
 let s:=state r.source
 let t:=state r.target
 let m:=if r.move=0 then Move.serve else Move.wait
 C2.allowed (C2.schedulerView s) m=true ∧
 C2.selected config s m (answer r.ticket)=t ∧
 t.fault=none ∧ (s.phase≠.fund → drainRank t<drainRank s)
instance (r : Row) : Decidable r.Correct := by unfold Row.Correct;infer_instance

end C4.Generated.Native2
