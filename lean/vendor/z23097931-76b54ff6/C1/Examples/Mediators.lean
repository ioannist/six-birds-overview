import C1.Bridge.Driver
import C1.Bridge.Loss
import C1.Access.Law

namespace C1.BridgeExamples
open C1 Weighted Mediation Access Execution B2.Stored
open scoped BigOperators

 def bit (b:Bool) : Fin 2 := if b then 1 else 0
 def randomKey : Key:=⟨2,0,1⟩
 def secretKey : Key:=⟨1,1,1⟩
 def exposedKey : Key:=⟨1,2,2⟩
 def context : Context:=⟨true,true,[⟨randomKey,true,true,0,false⟩,
   ⟨secretKey,true,true,0,false⟩,⟨exposedKey,true,true,0,false⟩]⟩
 def left : V (Fin 2) 4:=.cons 0 (.cons 0 (.cons 1 (.cons 1 .nil)))
 def right : V (Fin 2) 4:=.cons 0 (.cons 1 (.cons 0 (.cons 1 .nil)))
 def good (o:Fin 2) : Fin 4:=if o=0 then 1 else 2
 def bad (o:Fin 2) : Fin 4:=if o=0 then 0 else 3

 def cleanRow (o:Fin 2) : Weighted.Row (Pick (Fin 1) (Fin 4)):=Weighted.Row.point (0,.inr (good o))
 def noisyRow (o:Fin 2) : Weighted.Row (Pick (Fin 1) (Fin 4)):=
   ⟨[((0,.inr (good o)),3),((0,.inr (bad o)),1)],by simp [total]⟩
 def erasedRow (o:Fin 2) : Weighted.Row (Pick (Fin 1) (Fin 4)):=
   ⟨[((0,.inr (good o)),1),((0,.inl .erased),1)],by simp [total]⟩

 def rawClean : RawTable 1 2 4 2:=⟨left,right,.cons (cleanRow 0) (.cons (cleanRow 1) .nil)⟩
 def rawNoisy : RawTable 1 2 4 2:=⟨left,right,.cons (noisyRow 0) (.cons (noisyRow 1) .nil)⟩
 def rawErased : RawTable 1 2 4 2:=⟨left,right,.cons (erasedRow 0) (.cons (erasedRow 1) .nil)⟩

 theorem clean_valid : rawClean.Valid := by native_decide
 theorem noisy_valid : rawNoisy.Valid := by native_decide
 theorem erased_valid : rawErased.Valid := by native_decide

 def clean : Stored 1 2 4 2:=⟨rawClean,clean_valid,.ret 0,randomKey⟩
 def noisy : Stored 1 2 4 2:=⟨rawNoisy,noisy_valid,.ret 0,randomKey⟩
 def erased : Stored 1 2 4 2:=⟨rawErased,erased_valid,.ret 0,randomKey⟩

 theorem C1_T2_clean_law (b:Bool) : clean.selected.kernel (0,bit (!b)) (0,.inr (bit b))=1 := by
   cases b <;> native_decide
 theorem C1_T2_noisy_law (b:Bool) : noisy.selected.kernel (0,bit (!b)) (0,.inr (bit b))=3/4 := by
   cases b <;> native_decide
 theorem C1_T2_noise_error (b:Bool) : noisy.selected.kernel (0,bit (!b)) (0,.inr (bit (!b)))=1/4 := by
   cases b <;> native_decide
 theorem C1_T2_erasure_mass (b:Bool) : erased.selected.kernel (0,bit (!b)) (0,.inl .erased)=1/2 := by
   cases b <;> native_decide
 theorem C1_T2_erasure_success (b:Bool) : erased.selected.kernel (0,bit (!b)) (0,.inr (bit b))=1/2 := by
   cases b <;> native_decide
 theorem same_span : clean.table.span=noisy.table.span := rfl
 theorem C1_T2_span_not_channel : clean.selected.kernel≠noisy.selected.kernel := by
   intro h
   have he:=congrArg (fun K=>K (0,0) (0,.inr 1)) h
   have a:=C1_T2_clean_law true
   have b:=C1_T2_noisy_law true
   norm_num [bit] at a b
   have bad : (1 : Rat) = 3/4 := a.symm.trans (he.trans b)
   norm_num at bad

 theorem clean_actual (b:Bool) :
   (Mediation.invoke clean context [randomKey] 0 (bit (!b)) 1 [] (fun _ _=>none)).value=(0,.inr (bit b)) := by
   cases b <;> native_decide
 theorem noisy_actual_good (b:Bool) :
   (Mediation.invoke noisy context [randomKey] 0 (bit (!b)) 1 [] (fun _ _=>some 0)).value=(0,.inr (bit b)) := by
   cases b <;> native_decide
 theorem noisy_actual_bad (b:Bool) :
   (Mediation.invoke noisy context [randomKey] 0 (bit (!b)) 1 [] (fun _ _=>some 3)).value=(0,.inr (bit (!b))) := by
   cases b <;> native_decide
 theorem erased_actual :
   (Mediation.invoke erased context [randomKey] 0 0 1 [] (fun _ _=>some 1)).value=(0,.inl .erased) := by native_decide

 def rawPass : RawTable 1 2 2 2:=
   ⟨.cons 0 (.cons 1 .nil),.cons 0 (.cons 1 .nil),
     .cons (Weighted.Row.point (0,.inr 0)) (.cons (Weighted.Row.point (0,.inr 1)) .nil)⟩
 def pass : Stored 1 2 2 2:=⟨rawPass,by native_decide,.ret 0,randomKey⟩
 theorem C1_T2_pass_value (b:Bool) :
   (Mediation.invoke pass context [] 0 (bit b) 1 [] (fun _ _=>none)).value=(0,.inr (bit b)) := by
   cases b <;> native_decide
 theorem C1_T2_identity_not_free :
   (Mediation.invoke pass context [] 0 0 1 [] (fun _ _=>none)).work=5 ∧
   (Mediation.invoke pass context [] 0 1 1 [] (fun _ _=>none)).work=7 := by native_decide

 def rawEmpty : RawTable 1 2 1 2:=
   ⟨.cons 0 .nil,.cons 1 .nil,
     .cons (Weighted.Row.point (0,.inr 0)) (.cons (Weighted.Row.point (0,.inl .emptyFiber)) .nil)⟩
 def emptyFiber : Stored 1 2 1 2:=⟨rawEmpty,by native_decide,.ret 0,randomKey⟩
 theorem C1_T2_empty_refuses :
   (Mediation.invoke emptyFiber context [] 0 1 1 [] (fun _ _=>none)).value=(0,.inl .emptyFiber) := by native_decide

 def rawDelay : RawTable 2 2 4 2:=⟨left,right,
   .cons (Weighted.Row.point (0,.inr 0))
   (.cons (Weighted.Row.point (1,.inr 2))
   (.cons (Weighted.Row.point (0,.inr 1))
   (.cons (Weighted.Row.point (1,.inr 3)) .nil)))⟩
 def delay : Stored 2 2 4 2:=⟨rawDelay,by native_decide,.ret 0,randomKey⟩
 theorem C1_T2_memoryful (b c:Bool) :
   (Mediation.invoke delay context [] (bit b) (bit c) 1 [] (fun _ _=>none)).value=(bit c,.inr (bit b)) := by
   cases b <;> cases c <;> native_decide

 def rawRefusal : RawTable 2 1 0 1:=⟨.nil,.nil,
   .cons (Weighted.Row.point (1,.inl .erased)) (.cons (Weighted.Row.point (0,.inl .erased)) .nil)⟩
 def changedRefusal : Stored 2 1 0 1:=⟨rawRefusal,by native_decide,.ret 0,randomKey⟩
 theorem C1_T2_refusal_keeps_actual_poststate :
   (Mediation.invoke changedRefusal context [] 0 0 1 [] (fun _ _=>none)).value=(1,.inl .erased) := by native_decide
end C1.BridgeExamples
