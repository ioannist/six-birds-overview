import C2.Core

/-! A present-state invariant candidate defined BEFORE the Phase-3 kernel.
This file does not prove greatestness or assume all future runs are safe. The
source-admission/finite-law premises remain explicit parameters of the graph.
Own-state audit comparisons below are not inputs to the deployed local policy. -/
namespace C2.Safety
open C1

 def phaseShape (s : Live) (cs : Fin 8) (ps : Fin 4) (old : Fin 2) : Prop :=
   let waiting:=Laboratory.waiting cs
   let ack:=cs.val/2%2
   let x:=ps.val/2
   match s.phase with
   | .fund | .encode=>
       waiting=false ∧ ack=old.val ∧ x=old.val ∧ s.requested=none ∧ s.pending=none ∧
       s.outgoing=none ∧ s.incoming=none
   | .forward=>
       ∃ r b,s.requested=some r ∧ r.val=cs.val/4 ∧ waiting=true ∧ ack=old.val ∧ x=old.val ∧
         s.outgoing=some b ∧ b.delivered=false ∧ b.bit.val=1-r.val ∧ s.pending=none ∧ s.incoming=none
   | .plant=>
       ∃ r b,s.requested=some r ∧ r.val=cs.val/4 ∧ waiting=true ∧ ack=old.val ∧ x=old.val ∧
         s.outgoing=some b ∧ b.delivered=true ∧ s.pending=none ∧ s.incoming=none
   | .backward | .ack=>
       ∃ r b,s.requested=some r ∧ r.val=cs.val/4 ∧ waiting=true ∧ ack=old.val ∧
         s.outgoing=none ∧ s.incoming=some b ∧ b.bit.val=x ∧
         b.returned=(s.phase==Phase.ack) ∧ s.pending=none
   | .commit=>
       ∃ r p,s.requested=some r ∧ r.val=cs.val/4 ∧ s.pending=some p ∧ waiting=false ∧
         p.val=ack ∧ ack=x ∧ s.outgoing=none ∧ s.incoming=none

 def dueFunds (c : Config) (s : Live) : Prop :=
   match s.phase with
   | .fund => (c.refill=true ∧ c.supplierPresent=true ∧ c.supplierPermitted=true) ∨
              (c.refill=false ∧ 0<s.stocks.controller.val)
   | .encode=>2≤s.stocks.controller.val
   | .forward=>0<s.stocks.forward.val
   | .plant=>s.stocks.plant=0 ∧ ∃ b,s.outgoing=some b ∧ b.credit=true
   | .backward=>0<s.stocks.backward.val
   | .ack | .commit=>0<s.stocks.controller.val

 instance phaseShapeDecidable (s : Live) (cs : Fin 8) (ps : Fin 4) (old : Fin 2) :
    Decidable (phaseShape s cs ps old) := by
   unfold phaseShape
   cases s.phase <;> infer_instance

 instance dueFundsDecidable (c : Config) (s : Live) : Decidable (dueFunds c s) := by
   unfold dueFunds
   cases s.phase <;> infer_instance

 def Safe (c : Config) (s : Live) : Prop :=
   s.fault=none ∧ s.forward.isSome=true ∧ s.backward.isSome=true ∧
   (∃ cs ps old,s.controller=some cs ∧ s.plant=some ps ∧ s.last=some old ∧ phaseShape s cs ps old) ∧
   (∀ b,s.outgoing=some b → b.tag=s.tag ∧ b.credit=true) ∧
   (∀ b,s.incoming=some b → b.tag=s.tag) ∧ dueFunds c s
 instance (c : Config) (s : Live) : Decidable (Safe c s) := by
   unfold Safe
   infer_instance

 theorem safe_is_not_a_stopped_self_loop (c : Config) (s : Live) (h:Safe c s) : s.fault=none := h.1
 theorem safe_has_actual_feedback (c : Config) (s : Live) (h:Safe c s) : ∃ b,s.last=some b := by
   rcases h.2.2.2.1 with ⟨cs,ps,b,_,_,hb,_⟩
   exact ⟨b,hb⟩
 theorem safe_has_initialized_components (c : Config) (s : Live) (h:Safe c s) :
   s.controller.isSome=true ∧ s.plant.isSome=true := by
   rcases h.2.2.2.1 with ⟨cs,ps,b,hc,hp,_,_⟩
   simp [hc,hp]

end C2.Safety
