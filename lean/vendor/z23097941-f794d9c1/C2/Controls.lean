import C2.Laws

namespace C2.Controls
open C1
open scoped BigOperators

 def solutions (f g : Bool → Bool) : Finset (Bool × Bool) :=
   Finset.univ.filter (fun p=>p.1=f p.2 ∧ p.2=g p.1)
 theorem unique_instantaneous : solutions (fun _=>false) not={(false,true)} := by decide
 theorem no_instantaneous : solutions not id=∅ := by decide
 theorem many_instantaneous : solutions id id={(false,false),(true,true)} := by decide
 theorem negation_no_point : ¬∃ b:Bool,b=(!b) := by decide

 def compatibilityMass (f g : Bool → Bool) : Rat :=
   ∑ a:Bool,∑ b:Bool,if a=f b ∧ b=g a then 1 else 0
 theorem cyclic_product_not_a_probability : compatibilityMass id id=2 ∧ compatibilityMass not id=0 := by
   have huniv : (Finset.univ : Finset Bool) = {false, true} := by decide
   have hfalse : {x ∈ ({false, true} : Finset Bool) | x = false} = {false} := by decide
   have htrue : {x ∈ ({false, true} : Finset Bool) | x = true} = {true} := by decide
   simp [compatibilityMass, huniv, hfalse, htrue]
   norm_num
 def fair : Bool → Rat := fun _=>1/2
 theorem stationary_not_instantaneous : (∀ b,fair (!b)=fair b) ∧ ¬∃ b:Bool,b=(!b) := by
   exact ⟨by intro b; rfl,negation_no_point⟩

 def bare (last : Option (Fin 2)) : C2.Live :=
   ⟨some 0,some 0,some 0,some 0,last,none,none,false,.encode,false,none,none,.empty,C2.Stocks.initial,none⟩
 def config : C2.Config := ⟨{},C2.complement,true,true,true⟩
 theorem missing_delay_is_not_an_inhabitant :
   (C2.stepAt config (bare none) .serve 0 (fun _ _=>some 0)).next.fault=
     some (.network .missingFeedback) := by decide
 theorem a_private_mode_is_not_a_policy_argument :
   ∀ old:Fin 2,(C2.complement.choose old).1.val=1-old.val := C2.complement_choice
 theorem immediate_double_wait_refused :
   C2.allowed ⟨.encode,true,false,false,false⟩ .wait=false := by decide

/-- A received acknowledgment has not become the policy's delay input until a
separate commit; the old value and pending value may genuinely differ. -/
 def awaitingCommit : C2.Live :=
   ⟨some 6,some 2,some 0,some 0,some 0,some 1,some 1,false,.commit,false,none,none,.empty,C2.Stocks.initial,none⟩
 theorem actual_commit_changes_delay :
   awaitingCommit.last=some 0 ∧
   (C2.stepAt config awaitingCommit .serve 0 (fun _ _=>some 0)).next.last=some 1 := by decide

/-- Finite countermodel of an omitted release condition; a time-independent
summary cannot identify these different admission outcomes. -/
 def timed : C1.Execution.Context :=
   ⟨true,true,[⟨⟨1,0,1⟩,true,true,2,false⟩]⟩
 theorem omitted_release_changes_gate :
   (C1.Execution.gate timed ⟨1,0,1⟩ 0 [] 4 (fun _ _=>some 0)).fault=some .unreleased ∧
   (C1.Execution.gate timed ⟨1,0,1⟩ 2 [] 4 (fun _ _=>some 0)).fault=none := by decide

 def freshContext : C1.Execution.Context :=
   ⟨true,true,[⟨⟨1,0,1⟩,true,true,0,true⟩]⟩
 theorem a_missing_reply_still_consumes :
   let q:=C1.Execution.gate freshContext ⟨1,0,1⟩ 0 [] 4 (fun _ _=>none)
   q.used=[⟨1,0,1⟩] ∧ q.fault=some .missingTicket := by decide

end C2.Controls
