import C4.Certificate.Core
import C4.Square.Exact
import C4.Contract.Replacement
import C4.Deployment.Invariant

namespace C4.Certificate
open C4.Receipt.Concrete C4.Builder

/-- The central finite-episode assembly theorem: independently checked execution,
received cells and actual production equations construct the whole and derive
its selected interface, readback, audit and history consequences. -/
theorem C4_T7_mutual_ontogenesis (e:Evidence) (ok:reciprocalCheck e=true) :
 let p:=assemble e
 restore p.initial=e.initial ∧ restore p.final=e.final ∧
 Corresponds (restore p.initial) (restore p.final) p.events ∧
 (∀ b a:Fin 2,exchange (restore p.final) [b.val,a.val]=some [b.val,a.val]) ∧
 (∀ k:Nat,k<p.events.length*11 →
   C4.Audit.lookup p.cells k=C4.Receipt.Views.expected p.events k) ∧
 (∀ v:Snapshot→Int,((word p.events).map (C4.History.change v)).sum=
   v (restore p.final)-v (restore p.initial)) := by
 obtain ⟨common,links⟩:=(C4_T7_reciprocal_check_iff e).mp ok
 obtain ⟨ca,cb⟩:=C4_T7_linked_installed_pair links
 dsimp only [assemble]
 refine ⟨C4_T7_whole_readback _,C4_T7_whole_readback _,?_,?_,?_,?_⟩
 · simpa only [C4_T7_whole_readback] using common.1
 · intro b a
   rw [C4_T7_whole_readback]
   unfold exchange
   rw [ca,cb]
   exact C4.Builder.Integration.C4_T4_frame_each_mask e.initial.mask b a
 · intro k hk
   exact C4.Receipt.Views.C4_T5_received_merge e.events e.cells common.2.1 common.2.2 k hk
 · intro v
   simpa only [C4_T7_whole_readback] using
    C4.History.C4_T5_telescope v (word e.events) e.initial e.final common.1.2

/-- Native context preservation consumes the returned decoded command. -/
theorem C4_T7_native_context {Y:Type} (e:Evidence) (ok:reciprocalCheck e=true)
 (native:Nat→Y) (b:Fin 2) :
 (exchange e.final [b.val,0]).map (fun out=>native out[0]!)=some (native b.val) := by
 have h:exchange e.final [b.val,0]=some [b.val,0] := by
  have out:=(C4_T7_mutual_ontogenesis e ok).2.2.2.1 b 0
  simpa [assemble,C4_T7_whole_readback] using out
 rw [h]
 rfl

/-- Exact command preservation is derived on the fixed old domain; it does not
say every future observation is unchanged. -/
theorem C4_T7_old_domain_square (e:Evidence) (ok:reciprocalCheck e=true) :
 ∀ b:Fin 2,exchange e.final [b.val,0]=some [b.val,0] := by
 intro b
 have h:=(C4_T7_mutual_ontogenesis e ok).2.2.2.1 b 0
 simpa [assemble,C4_T7_whole_readback] using h

/-- Generic deployment sufficiency keeps all successors constrained. The local
simulation and invariant premises are discharged by the earlier deployment
proofs in their native/source scope, not by the receipt tag. -/
theorem C4_T7_shared_invariant {S X:Type} (old:S→S→Prop)(new:X→X→Prop)
 (R:S→X→Prop)(safe:S→Prop)
 (pres:∀ s t,safe s → old s t → safe t)
 (sim:∀ s x y,R s x → new x y → ∃ t,(t=s ∨ old s t) ∧ R t y)
 {s x y xs}(hs:safe s)(hr:R s x)(path:C4.Deployment.Path new x xs y):
 ∃ t,safe t∧R t y :=
 C4.Deployment.C4_T3_relational_invariant old new R safe pres sim hs hr path

/-- The exact fixed-host simulation is a positive comparison, not an axiom
that excludes reduction by definition. Prefix uses only the current input. -/
theorem C4_T7_fixed_host {I O:Type} (step:Snapshot→I→Snapshot×O)
 (s:Snapshot)(xs:List I) :
 C4.Flatten.flatRun enclose (fun w=>some (restore w)) step (enclose s) xs=
 some (enclose (C4.Flatten.run step s xs).1,(C4.Flatten.run step s xs).2) := by
 apply C4.Flatten.C4_T6_finite_word_simulation
 intro x
 simp [C4_T7_whole_readback]

theorem C4_T7_prefix_no_future {I O:Type} (step:Snapshot→I→Snapshot×O)
 (s:Snapshot) (pre left right:List I):
 ((C4.Flatten.run step s (pre++left)).2.take pre.length)=
 ((C4.Flatten.run step s (pre++right)).2.take pre.length) :=
 C4.Flatten.C4_T6_prefix_causality step s pre left right

/-- Every admitted one-step codec still spends its actual work. -/
theorem C4_T7_codec_allowance (m b:Fin 2) :
 let old:=C4.Examples.CodecContract.row [16,0] [32,0] b.val
 let new:=C4.Examples.CodecContract.row [17,m.val] [33,m.val] b.val
 old=some [(⟨b.val,b.val,0,8⟩,1)] ∧ new=some [(⟨b.val,b.val,0,12⟩,1)] := by
 fin_cases m <;> fin_cases b <;> decide

/-- Completed compilers do not create permanent reserves. -/
theorem C4_T7_finite_reserve (remaining paid opening:Nat)
 (h:remaining+paid=opening):paid≤opening := by omega
end C4.Certificate

namespace C4.Certificate
/-- Both routes use this episode's actual old/new active code, not an unrelated
reference endpoint. The frozen old-code fields are explicit in the input gate. -/
theorem C4_T7_actual_bridge_square (e:Evidence) (ok:reciprocalCheck e=true) (b:Fin 2):
 exchange e.final [b.val,0]=exchange e.initial [b.val,0] := by
 have links:=((C4_T7_reciprocal_check_iff e).mp ok).2
 rcases links with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,oldA,oldB,_⟩
 rw [C4_T7_old_domain_square e ok b]
 unfold exchange
 rw [oldA,oldB]
 fin_cases b <;> decide
end C4.Certificate
