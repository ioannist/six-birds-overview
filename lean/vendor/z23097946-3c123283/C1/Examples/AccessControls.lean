import C1.Examples.Mediators

namespace C1.AccessExamples
open C1 Access Execution Mediation BridgeExamples

 def sensitive : Program Nat:=.ask secretKey 2 (by decide) (fun t=>.ret t.val)
 def redundant : Program Nat:=.ask secretKey 2 (by decide) (fun _=>.ret 0)
 def repaired : Program Nat:=.ret 0
 def exposed : Program Nat:=.ask exposedKey 2 (by decide) (fun t=>.ret t.val)

 theorem C1_T3_private_refused :
   (eval context [randomKey] 0 (fun _ _=>some 1) sensitive []).value=.error .undeclaredAccess := by native_decide
 theorem C1_T3_redundant_refused :
   (eval context [randomKey] 0 (fun _ _=>some 1) redundant []).value=.error .undeclaredAccess := by native_decide
 theorem diagnostic_sensitive :
   (eval context [secretKey] 0 (fun _ _=>some 0) sensitive []).value≠
   (eval context [secretKey] 0 (fun _ _=>some 1) sensitive []).value := by native_decide
 theorem diagnostic_redundant_value (b:Bool) :
   (eval context [secretKey] 0 (fun _ _=>some (bit b).val) redundant []).value=.ok 0 := by
   cases b <;> native_decide
 theorem C1_T3_denotation_does_not_certify_access :
   ∃ r∈(eval context [secretKey] 0 (fun _ _=>some 1) redundant []).records,
      ¬Compliant [randomKey] r := by
   refine ⟨.admitted (gate context secretKey 0 [] 2 (fun _ _=>some 1)),?_,?_⟩
   · native_decide
   · unfold Compliant
     native_decide
 theorem lawful_public_repair :
   (eval context [randomKey] 0 (fun _ _=>none) repaired []).value=.ok 0 ∧
   (eval context [randomKey] 0 (fun _ _=>none) repaired []).records=[] := by native_decide
 theorem named_exposure_repair :
   (eval context [exposedKey] 0 (fun _ _=>some 1) exposed []).value=.ok 1 := by native_decide

 def futureContext : Context:=⟨true,true,[⟨randomKey,true,true,2,false⟩]⟩
 def finiteAsk : Program Nat:=.ask randomKey 2 (by decide) (fun t=>.ret t.val)
 theorem C1_T3_finite_use_not_release :
   (eval futureContext [randomKey] 0 (fun _ _=>some 1) finiteAsk []).value=.error (.node .unreleased) := by native_decide
 def onceContext : Context:=⟨true,true,[⟨randomKey,true,true,0,true⟩]⟩
 def twice : Program Nat:=.ask randomKey 2 (by decide) (fun _=>finiteAsk)
 theorem C1_T3_release_not_replay :
   (eval onceContext [randomKey] 0 (fun _ _=>some 1) twice []).value=.error (.node .consumed) ∧
   (eval onceContext [randomKey] 0 (fun _ _=>some 1) twice []).used=[randomKey] := by native_decide

 def badSetup : Program (Fin 2):=.ask secretKey 2 (by decide) (fun t=>.ret t)
 theorem C1_T3_initializer_refused :
   (Access.«initialize» badSetup context [randomKey] (fun _ _=>some 1) 0 []).1.stopped=
      some .undeclaredAccess := by native_decide

 def preloaded (future:Bool) : Access.Session (Fin 2):=⟨some (bit future),0,[],none⟩
 def delayedOutput (_:Access.Session (Fin 2)) : Option Bool:=none
 theorem C1_T3_public_delay_not_setup_causality :
   delayedOutput (preloaded false)=delayedOutput (preloaded true) ∧
   (preloaded false).memory≠(preloaded true).memory := by native_decide

 def secretDecoder (h b:Bool) : Bool:=xor h b
 theorem C1_T3_decoder_parameter_is_input : secretDecoder false false≠secretDecoder true false := by native_decide
 theorem deterministic_prediction_is_not_private_read (b:Bool) :
   (eval context [] 0 (fun _ _=>none) (.ret (!b)) []).records=[] := by rfl
end C1.AccessExamples
