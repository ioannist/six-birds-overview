import C4.Builder.Capacity
import C4.Deployment.Invariant
/-! Connect the actual compiler output to the previous staged consumer. The
quiescent native boundary is a separate, inherited deployment requirement. -/
namespace C4.Builder.Integration
open C4.Builder

def returnedTargets (mask : Fin 2) : Option (List Nat × List Nat) :=
 let b:=run .B (some [0,1,2]) mask allRights (program .B) fresh
 let a:=run .A b.next.table 0 allRights (program .A) fresh
 a.next.committed.bind (fun ca=>b.next.committed.map (fun cb=>(ca,cb)))

 theorem C4_T4_actual_return_pair (mask : Fin 2) :
    returnedTargets mask=some ([17,mask.val],[33,mask.val]) := by
 fin_cases mask <;> decide

 theorem C4_T4_returned_pair_preserves_contract (mask : Fin 2) :
    C4.Deployment.pairOK [17,mask.val] [33,mask.val] := by fin_cases mask <;> decide

 def prepared : C4.Deployment.Control :=
  ⟨2,[16,0],[32,0],none,none,none,6,8,2,2⟩

 def finish : C4.Deployment.Control → List (Nat × Option (List Nat)) → C4.Deployment.Outcome
  | s,[]=>⟨s,true,none⟩
  | s,(op,code)::ops=>
    let out:=C4.Deployment.step s op true true true code
    match out.error with
    | some _=>out
    | none=>finish out.next ops

 def deployReturned (s : C4.Deployment.Control) (targets : Option (List Nat × List Nat)) :
     Option C4.Deployment.Outcome := targets.map (fun p=>
  finish s [(2,some p.1),(3,some p.2),(4,none),(5,none),(6,none),(7,none)])

 theorem C4_T4_constructed_install (mask : Fin 2) :
   let out:=deployReturned prepared (returnedTargets mask)
   out.map (fun r=>r.next.activeA)=some [17,mask.val] ∧
   out.map (fun r=>r.next.activeB)=some [33,mask.val] ∧
   out.map (fun r=>r.next.mode)=some 8 ∧
   out.map (fun r=>r.error)=some none := by fin_cases mask <;> decide

 theorem C4_T4_no_producer_no_install : deployReturned prepared none=none := rfl

 theorem C4_T4_corrupt_produced_artifact_not_replaced :
   let out:=deployReturned prepared (some ([99,0],[33,1]))
   out.map (fun r=>r.next.stagedA)=some (some [99,0]) ∧
   out.map (fun r=>r.next.mode)=some 4 := by decide

 theorem C4_T4_whole_producer_frame {S W : Type} (q:S→W) (d:W→S)
    (h:∀ s,d (q s)=s) (s:S) (mask : Fin 2) :
    (d (q s),returnedTargets mask)=(s,returnedTargets mask) := by rw [h]

 theorem C4_T4_builder_native_stutter {S V : Type} (read:S→V)
    (native:S) (mask : Fin 2) :
    read (native,returnedTargets mask).1=read native := rfl

/-- The peer's local mask affects the returned table: it is not a fixed ignored message. -/
 theorem C4_T4_actual_peer_variation : returnedTargets 0≠returnedTargets 1 := by decide

/-- The outputs can be represented by a larger fixed host; strictness is not inferred. -/
 theorem C4_T4_target_pair_representable (mask : Fin 2) :
   ∃ x : (List Nat × List Nat),returnedTargets mask=some x :=
 ⟨([17,mask.val],[33,mask.val]),C4_T4_actual_return_pair mask⟩

 theorem C4_T4_frame_each_mask (mask b a : Fin 2) :
    (C4.Examples.Codec.interpret [17,mask.val] [b.val,a.val]).bind
      (C4.Examples.Codec.interpret [33,mask.val])=some [b.val,a.val] := by
   fin_cases mask <;> fin_cases b <;> fin_cases a <;> decide

 theorem C4_T4_native_context_both_masks {Y : Type} (native : Nat→Y) (mask b : Fin 2) :
    (((C4.Examples.Codec.interpret [17,mask.val] [b.val,0]).bind
      (C4.Examples.Codec.interpret [33,mask.val])).map (fun out=>native out[0]!))=some (native b.val) := by
   have hframe : (C4.Examples.Codec.interpret [17,mask.val] [b.val,0]).bind
       (C4.Examples.Codec.interpret [33,mask.val]) = some [b.val,0] := by
     simpa using C4_T4_frame_each_mask mask b (0 : Fin 2)
   rw [hframe]
   rfl

/-- Current operative workspaces are retained, not inferred from an old receipt. -/
structure Carried (Native Kit : Type) where
 native : Native
 a : Work
 b : Work
 linkA : Nat
 linkB : Nat
 kit : Kit

 def encloseCarried {N W K : Type} (q:N→W) (s:Carried N K) : Carried W K :=
   ⟨q s.native,s.a,s.b,s.linkA,s.linkB,s.kit⟩
 def decodeCarried {N W K : Type} (d:W→N) (s:Carried W K) : Carried N K :=
   ⟨d s.native,s.a,s.b,s.linkA,s.linkB,s.kit⟩
 theorem C4_T4_whole_retains_current_workspaces {N W K : Type} (q:N→W) (d:W→N)
    (h:∀ n,d (q n)=n) (s:Carried N K) : decodeCarried d (encloseCarried q s)=s := by
   cases s
   simp [encloseCarried,decodeCarried,h]
 theorem C4_T4_component_store_read {N W K : Type} (q:N→W) (s:Carried N K) :
    (encloseCarried q s).a=s.a ∧ (encloseCarried q s).b=s.b := ⟨rfl,rfl⟩

end C4.Builder.Integration
