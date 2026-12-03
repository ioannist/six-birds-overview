import C1.Protocol.Model

/-! The finite table protocol is a projection of the ACTUAL previous interpreters,
under explicit reusable/all-released context. This is not a declaration that an
arbitrary bridge satisfies a specification. Timed and one-shot cases remain in
the full runtime and fault-inclusive conditional trace law. -/
namespace C1.Protocol.Refinement
open C1 Execution Mediation Weighted Model
open scoped BigOperators

 def plantKey : Key := ⟨1,0,1⟩
 def controllerKey : Key := ⟨0,0,1⟩
 def context : Context := ⟨true,true,[⟨BridgeExamples.randomKey,true,true,0,false⟩,
                                    ⟨plantKey,true,true,0,false⟩]⟩
 def config (mode : Mode) : Config 1 4 1 2 :=
  ⟨Model.forward mode,BridgeExamples.pass,context,context,context,context,
    [BridgeExamples.randomKey],[],controllerKey,plantKey⟩

 def embed (a : Packet) (tick : Nat) (used : List Key) (work completed : Nat) : State 1 1 :=
  ⟨some a.controller,some a.plant,some 0,some 0,tick,used,a.fault,work,completed⟩

 def project (s : State 1 1) (message : Fin 2) : Packet :=
   ⟨s.controller.getD 0,s.plant.getD 0,message,s.fault⟩

 def projectResult (old : Packet) (r : Result 1 1) : Packet :=
   project r.1 (r.2.2.getD old.message)

 theorem project_embed (a : Packet) (tick : Nat) (used : List Key) (w n : Nat) :
   project (embed a tick used w n) a.message=a := by cases a; rfl

/-- One-call ticket fixture, not a source-law assertion. -/
 def response (t : Nat) : Provider := fun _ _=>some t

 theorem map_selected_ticket {M : Type} [DecidableEq M]
    (B : Mediation.Selected (Fin 1) (Fin 2) M (Fin 2))
    (ph : Phase) (a : Packet) (z : Fin 1) (o : Fin 2) (t : Nat) :
    Model.mapBridge ph a (((Weighted.select (B.row z o).cells t).map
      (Mediation.decode B.span)).getD (z,.inl (.node .invalidTicket))) =
    (Weighted.select (Mediation.mapRow (Model.mapBridge ph a) (B.deliveredRow z o)).cells t).getD
      (Model.fail ph (.node .invalidTicket) a) := by
  simp only [Mediation.Selected.deliveredRow,Mediation.mapRow,Mediation.select_map]
  generalize hq : Weighted.select (B.row z o).cells t = q
  cases q with
  | none => simp [hq,Model.mapBridge,Model.fail,Mediation.decode]
  | some x =>
    rcases x with ⟨z,f|m⟩ <;> simp [hq,Model.mapBridge,Model.fail,Mediation.decode]

 theorem map_plant_ticket (a : Packet) (r : Weighted.Row (Value 4 2)) (t : Nat) :
    Model.mapPlant a ((Weighted.select r.cells t).getD (.inl .invalidTicket)) =
    (Weighted.select (Mediation.mapRow (Model.mapPlant a) r).cells t).getD
      (Model.fail .plant (.node .invalidTicket) a) := by
  simp only [Mediation.mapRow,Mediation.select_map]
  generalize hq : Weighted.select r.cells t = q
  cases q with
  | none => simp [hq,Model.mapPlant,Model.fail]
  | some x => cases x <;> simp [hq,Model.mapPlant,Model.fail]

 theorem map_controller_ticket (ack : Bool) (a : Packet)
    (r : Weighted.Row (Value 8 4)) (t : Nat) :
    Model.mapController ack a ((Weighted.select r.cells t).getD (.inl .invalidTicket)) =
    (Weighted.select (Mediation.mapRow (Model.mapController ack a) r).cells t).getD
      (Model.fail (if ack then .ack else .encode) (.node .invalidTicket) a) := by
  simp only [Mediation.mapRow,Mediation.select_map]
  generalize hq : Weighted.select r.cells t = q
  cases q with
  | none => simp [hq,Model.mapController,Model.fail]
  | some x => cases x <;> simp [hq,Model.mapController,Model.fail,controllerPort]

 theorem bridge_result_shape (ph : Phase) (cs : Fin 8) (ps : Fin 4) (msg : Fin 2)
    (v : Delivered (Fin 1) (Fin 2)) :
    ({controller := (some cs).getD 0,
      plant := (some ps).getD 0,
      message := (out (match v.2 with | .inl f => .error f | .inr o => .ok o)).getD msg,
      fault := stoppedAt ph (match v.2 with | .inl f => .error f | .inr o => .ok o)} : Packet) =
      Model.mapBridge ph ⟨cs,ps,msg,none⟩ v := by
  rcases v with ⟨z,f|o⟩ <;> simp [Model.mapBridge,Model.fail,out,stoppedAt]

 theorem plant_result_shape (cs : Fin 8) (ps : Fin 4) (msg : Fin 2)
    (v : Value 4 2) :
    ({controller := (some cs).getD 0,
      plant := (some (match v with | .inl _ => ps | .inr z => z.1)).getD 0,
      message := (out (plantPort v)).getD msg,
      fault := stoppedAt .plant (plantPort v)} : Packet) =
      Model.mapPlant ⟨cs,ps,msg,none⟩ v := by
  rcases v with f|z
  · rfl
  · rcases z with ⟨s,o⟩
    rfl

 theorem controller_ack_result_shape (cs : Fin 8) (ps : Fin 4) (msg : Fin 2)
    (v : Value 8 4) :
    ({controller := (some (match v with | .inl _ => cs | .inr z => z.1)).getD 0,
      plant := (some ps).getD 0,
      message := (out (controllerPort true v)).getD msg,
      fault := stoppedAt .ack (controllerPort true v)} : Packet) =
      Model.mapController true ⟨cs,ps,msg,none⟩ v := by
  rcases v with f|z
  · rfl
  · rcases z with ⟨s,o⟩
    unfold Model.mapController
    generalize hport : controllerPort true (.inr (s,o)) = port
    cases port <;> rfl

 def context_ready (tick : Nat) (used : List Key) :
    TicketReady context plantKey tick used ×
    TicketReady context BridgeExamples.randomKey tick used := by
  constructor
  · refine ⟨⟨plantKey,true,true,0,false⟩,2,?_,rfl,rfl,Nat.zero_le _,Or.inl rfl⟩
    rfl
  · refine ⟨⟨BridgeExamples.randomKey,true,true,0,false⟩,1,?_,rfl,rfl,Nat.zero_le _,Or.inl rfl⟩
    rfl

local macro "finish_actual_stage" : tactic => `(tactic|
  simp_all [call,config,context,controllerCall,plantCall,forwardCall,backwardCall,
    Local.step,Execution.admittedInvoke_unit_value,Execution.admittedInvoke_postState,
    Execution.gate,Execution.resolve,
    Mediation.step,Access.read,response,embed,projectResult,project,
    Model.choose,Model.row,Model.mapController,Model.mapPlant,Model.mapBridge,Model.fail,
    Model.forward,Model.rawWrong,Model.wrong,controllerPort,plantPort,taggedInput,out,stoppedAt,
    BridgeExamples.clean,BridgeExamples.noisy,BridgeExamples.erased,
    BridgeExamples.rawClean,BridgeExamples.rawNoisy,BridgeExamples.rawErased,
    BridgeExamples.cleanRow,BridgeExamples.noisyRow,BridgeExamples.erasedRow,
    BridgeExamples.left,BridgeExamples.right,BridgeExamples.good,BridgeExamples.bad,
    BridgeExamples.pass,BridgeExamples.rawPass,BridgeExamples.randomKey,plantKey,controllerKey,
    Mediation.Selected.deliveredRow,Mediation.Stored.selected,Mediation.RawTable.row,
    Mediation.RawTable.span,Mediation.decodeProbe,Mediation.decode,Mediation.mapRow,Mediation.mapCells,
    Mediation.total_map,Mediation.select_map,Option.getD_map,map_selected_ticket,map_plant_ticket,
    Row.point,Weighted.total,Weighted.select,C1.selectProbe,C1.row_tabulate,
    B2.Stored.V.get,B2.Stored.V.probe_value,
    Laboratory.plantCode,Laboratory.controllerCode,Laboratory.plantRow,
    Laboratory.controllerMeaning,Laboratory.waiting,Laboratory.packController,
    Laboratory.lastAck,Laboratory.lastCommand,Laboratory.output,
    Laboratory.visible,Laboratory.hidden,Laboratory.packPlant,Laboratory.threshold,
    Laboratory.controller_no_randomness,Laboratory.plant_ticket_denominator,Nat.add_assoc])

set_option maxHeartbeats 1000000 in
/- Primitive reduction uses the actual lookup/selector/gateway equations.
The finite case splits concern registered code, not arbitrary program analysis.
The clock and prior source account are universally quantified. -/
 theorem C1_T4_actual_stage (mode : Mode) (ph : Phase) (a : Packet)
    (tick : Nat) (used : List Key) (w n : Nat)
    (t : Fin (total (Model.row mode ph a).cells)) :
    projectResult a (call (config mode) (response t.val) (embed a tick used w n) ph a.message)=
      Model.choose mode ph a t.val := by
  rcases a with ⟨cs,ps,msg,fault⟩
  cases fault with
  | some f=>simp [call,embed,projectResult,project,Model.choose]
  | none=>
    cases ph with
    | encode =>
      have hden := Laboratory.controller_no_randomness cs (taggedInput false msg)
      have htotal : total (Model.row mode .encode ⟨cs,ps,msg,none⟩).cells=1 := by
        simpa [Model.row,Mediation.mapRow] using hden
      have ht0 : t.val=0 := by omega
      have hv := Execution.admittedInvoke_unit_value Laboratory.controllerCode context controllerKey
        cs (taggedInput false msg) tick used (response t.val) rfl rfl hden
      fin_cases cs <;> fin_cases msg <;> finish_actual_stage
    | forward =>
      have hca : context.active=true := rfl
      have hce : context.executionPermitted=true := rfl
      have htotal : total (Model.row mode .forward ⟨cs,ps,msg,none⟩).cells=
          total ((Model.forward mode).table.row 0 msg).cells := by
        simp [Model.row,Mediation.mapRow,Mediation.Selected.deliveredRow,
          Mediation.Stored.selected]
      let tt : Fin (total ((Model.forward mode).table.row 0 msg).cells) :=
        ⟨t.val,by omega⟩
      have hkey : (Model.forward mode).key=BridgeExamples.randomKey := by
        cases mode <;> rfl
      have hv := Mediation.C1_T2_invocation_ticket (Model.forward mode) context
        [BridgeExamples.randomKey] 0 msg tick used (by simpa [hkey])
        (by simpa [hkey] using (context_ready tick used).2) tt
      dsimp [tt] at hv
      simp only [call,config,embed,forwardCall,Mediation.step,response,projectResult,project,hca,hce,
        Option.isSome_none,Bool.false_eq_true,if_false,Bool.not_true]
      generalize hr : Mediation.invoke (Model.forward mode) context [BridgeExamples.randomKey]
        0 msg tick used (response t.val) = r at ⊢
      rcases r with ⟨rv,ru,rr,rwork⟩
      simp only at ⊢
      have hvalue : rv =
          (Option.map (Mediation.decode (Model.forward mode).table.span)
            (Weighted.select ((Model.forward mode).table.row 0 msg).cells t.val)).getD
              (0,.inl (.node .invalidTicket)) := by
        calc
          rv = (Mediation.invoke (Model.forward mode) context [BridgeExamples.randomKey]
              0 msg tick used (response t.val)).value := by
                simpa using (congrArg (fun q : Mediation.RunResult 1 2 => q.value) hr).symm
          _ = _ := by simpa [response] using hv
      have hm : Model.mapBridge .forward ⟨cs,ps,msg,none⟩ rv =
          Model.choose mode .forward ⟨cs,ps,msg,none⟩ t.val := by
        rw [hvalue]
        simpa [Model.choose,Model.row] using
          (map_selected_ticket (Model.forward mode).selected .forward ⟨cs,ps,msg,none⟩ 0 msg t.val)
      rcases rv with ⟨rz,rf|ro⟩ <;>
        simpa [Model.mapBridge,Model.fail,out,stoppedAt] using hm
    | plant =>
      have htotal : total (Model.row mode .plant ⟨cs,ps,msg,none⟩).cells=
          total (Laboratory.plantCode.row ps msg).cells := by
        simp [Model.row,Mediation.mapRow]
      let tt : Fin (total (Laboratory.plantCode.row ps msg).cells) :=
        ⟨t.val,by omega⟩
      have hv : (Execution.admittedInvoke Laboratory.plantCode context plantKey ps msg tick used
          (response t.val)).value =
          (Weighted.select (Laboratory.plantCode.row ps msg).cells tt.val).getD (.inl .invalidTicket) := by
        rw [Execution.active_local context rfl rfl]
        exact Execution.invoked_ticket Laboratory.plantCode context plantKey ps msg tick used
          (context_ready tick used).1 tt
      dsimp [tt] at hv
      have hp := Execution.admittedInvoke_postState Laboratory.plantCode context plantKey ps msg
        tick used (response t.val) rfl rfl
      simp only [call,config,embed,plantCall,Local.step,response,projectResult,project,
        Option.isSome_none,Bool.false_eq_true,if_false,Bool.not_true]
      generalize hr : Execution.admittedInvoke Laboratory.plantCode context plantKey ps msg tick used
        (response t.val) = r at hp hv ⊢
      rcases r with ⟨rv,rpost,ru,rq,rwork⟩
      simp only at hp hv ⊢
      have hm : Model.mapPlant ⟨cs,ps,msg,none⟩ rv =
          Model.choose mode .plant ⟨cs,ps,msg,none⟩ t.val := by
        rw [hv]
        simpa [Model.choose,Model.row] using
          (map_plant_ticket ⟨cs,ps,msg,none⟩ (Laboratory.plantCode.row ps msg) t.val)
      rcases rv with rf|rz
      · simp at hp
        subst rpost
        simpa [Model.mapPlant,Model.fail,plantPort,out,stoppedAt] using hm
      · rcases rz with ⟨rs,ro⟩
        simp at hp
        subst rpost
        simpa [Model.mapPlant,plantPort,out,stoppedAt] using hm
    | backward =>
      have hca : context.active=true := rfl
      have hce : context.executionPermitted=true := rfl
      have hden : total (BridgeExamples.pass.table.row 0 msg).cells=1 := by
        fin_cases msg <;> native_decide
      have htotal : total (Model.row mode .backward ⟨cs,ps,msg,none⟩).cells=1 := by
        simpa [Model.row,Mediation.mapRow,Mediation.Selected.deliveredRow] using hden
      have ht0 : t.val=0 := by omega
      have hv := Mediation.invoke_unit_value BridgeExamples.pass context [] 0 msg tick used
        (response t.val) hden
      simp only [call,config,embed,backwardCall,Mediation.step,response,projectResult,project,hca,hce,
        Option.isSome_none,Bool.false_eq_true,if_false,Bool.not_true]
      generalize hr : Mediation.invoke BridgeExamples.pass context [] 0 msg tick used
        (response t.val) = r at ⊢
      rcases r with ⟨rv,ru,rr,rwork⟩
      simp only at ⊢
      have hvalue : rv =
          (Option.map (Mediation.decode BridgeExamples.pass.table.span)
            (Weighted.select (BridgeExamples.pass.table.row 0 msg).cells 0)).getD
              (0,.inl (.node .invalidTicket)) := by
        calc
          rv = (Mediation.invoke BridgeExamples.pass context [] 0 msg tick used
              (response t.val)).value := by
                simpa using (congrArg (fun q : Mediation.RunResult 1 2 => q.value) hr).symm
          _ = _ := by simpa [response] using hv
      have hm : Model.mapBridge .backward ⟨cs,ps,msg,none⟩ rv =
          Model.choose mode .backward ⟨cs,ps,msg,none⟩ t.val := by
        rw [hvalue, ht0]
        simpa [Model.choose,Model.row] using
          (map_selected_ticket BridgeExamples.pass.selected .backward ⟨cs,ps,msg,none⟩ 0 msg 0)
      rcases rv with ⟨rz,rf|ro⟩ <;>
        simpa [Model.mapBridge,Model.fail,out,stoppedAt] using hm
    | ack =>
      have hden := Laboratory.controller_no_randomness cs (taggedInput true msg)
      have htotal : total (Model.row mode .ack ⟨cs,ps,msg,none⟩).cells=1 := by
        simpa [Model.row,Mediation.mapRow] using hden
      have ht0 : t.val=0 := by omega
      have hv := Execution.admittedInvoke_unit_value Laboratory.controllerCode context controllerKey
        cs (taggedInput true msg) tick used (response t.val) rfl rfl hden
      have hp := Execution.admittedInvoke_postState Laboratory.controllerCode context controllerKey
        cs (taggedInput true msg) tick used (response t.val) rfl rfl
      simp only [call,config,embed,controllerCall,Local.step,response,projectResult,project,
        Option.isSome_none,Bool.false_eq_true,if_false,if_true,Bool.not_true]
      generalize hr : Execution.admittedInvoke Laboratory.controllerCode context controllerKey cs
        (taggedInput true msg) tick used (response t.val) = r at hp hv ⊢
      rcases r with ⟨rv,rpost,ru,rq,rwork⟩
      simp only at hp hv ⊢
      have hm : Model.mapController true ⟨cs,ps,msg,none⟩ rv =
          Model.choose mode .ack ⟨cs,ps,msg,none⟩ t.val := by
        rw [hv, ht0]
        simpa [Model.choose,Model.row] using
          (map_controller_ticket true ⟨cs,ps,msg,none⟩
            (Laboratory.controllerCode.row cs (taggedInput true msg)) 0)
      rcases rv with rf|rz
      · simp at hp
        subst rpost
        simpa [Model.mapController,Model.fail,controllerPort,out,stoppedAt] using hm
      · rcases rz with ⟨rs,ro⟩
        simp at hp
        subst rpost
        unfold Model.mapController at hm
        generalize hport : controllerPort true (.inr (rs,ro)) = port at hm ⊢
        cases port <;> simpa [out,stoppedAt,Model.fail] using hm

 theorem C1_T4_actual_stage_histogram (mode : Mode) (ph : Phase) (a y : Packet)
    (tick : Nat) (used : List Key) (w n : Nat) :
    ((∑ t:Fin (total (Model.row mode ph a).cells),
      if projectResult a (call (config mode) (response t.val) (embed a tick used w n) ph a.message)=y
      then 1 else 0 : Nat):Rat) /total (Model.row mode ph a).cells=Model.kernel mode ph a y := by
  simp_rw [C1_T4_actual_stage]
  exact Model.C1_T4_stage_histogram mode ph a y

 theorem C1_T4_constructed_initial (mode : Mode) (cs : Fin 8) (ps : Fin 4)
    (tick : Nat) (used : List Key) (p : Provider) :
    «initialize» (config mode) p cs ps tick used =
    ⟨some cs,some ps,some 0,some 0,tick+2,used,none,2,0⟩ := by
  cases mode <;>
    simp [«initialize»,config,Model.forward,Model.wrong,BridgeExamples.clean,BridgeExamples.noisy,
      BridgeExamples.erased,BridgeExamples.pass,Mediation.start,Access.eval,context,Nat.add_assoc]

end C1.Protocol.Refinement
