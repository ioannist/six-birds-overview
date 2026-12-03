import C2.Native

/-! A literal finite delayed coordinator. Preparation uses the OLD last-received
bit. A successful acknowledgment fills pending; only a later commit replaces
last. Intermediate C1 failures are retained, not converted into successful edges.
Every quota/cap updater is fixed here, before any viability computation. -/
namespace C2
open C1 C1.Execution

structure Config where
  native : Native.Parameters
  policy : Policy
  refill : Bool := true
  supplierPresent : Bool := true
  supplierPermitted : Bool := true

structure Delta where
  work : Nat := 0
  spent : Nat := 0
  supplied : Nat := 0
  senderToBuffer : Nat := 0
  bufferToPlant : Nat := 0
  completed : Nat := 0

structure StepResult where
  next : Live
  delta : Delta
  native : List (C1.Protocol.Event 1 1) := []
  policyInput : Option (Fin 2) := none
  policyOutput : Option (Fin 2) := none

structure Prepared where
  live : Live
  phase : Phase
  input : Fin 2
  cost : Delta
  policyInput : Option (Fin 2) := none
  policyOutput : Option (Fin 2) := none

inductive Preparation where
  | done (r : StepResult)
  | call (r : Prepared)

 def stop (s : Live) (f : NetFault) (d : Delta := ⟨1,0,0,0,0,0⟩) : Preparation :=
   .done ⟨{s with fault:=some (.network f)},d,[],none,none⟩
 def pay (s : Live) (i : Fin 4) (k : Live → Preparation) : Preparation :=
   match s.stocks.pay i with
   | none=>stop s .insolvent
   | some b=>k {s with stocks:=b}

 def prepare (c : Config) (s : Live) (m : Move) : Preparation :=
   if s.fault.isSome then .done ⟨s,⟨0,0,0,0,0,0⟩,[],none,none⟩
   else if !(allowed (schedulerView s) m) then stop s .invalidSchedule
   else if stale s then stop s .staleMessage
   else
    let a:=aged s
    match m with
    | .wait=>pay a 0 (fun v=>.done ⟨{v with gap:=true},⟨1,1,0,0,0,0⟩,[],none,none⟩)
    | .serve=>
      let a:={a with gap:=false}
      match a.phase with
      | .fund=>
        if a.outgoing.isSome || a.incoming.isSome || a.pending.isSome then stop a .fullBuffer
        else if c.refill && !c.supplierPresent then stop a .supplierAbsent
        else if c.refill && !c.supplierPermitted then stop a .supplierDenied
        else
          let b:Stocks:=if c.refill then ⟨13,1,a.stocks.plant,1⟩ else a.stocks
          let amount:=if c.refill then 13-a.stocks.controller.val+1-a.stocks.forward.val+1-a.stocks.backward.val else 0
          pay {a with stocks:=b} 0 (fun v=>.done
            ⟨{v with phase:=.encode},⟨if c.refill then 4 else 1,1,amount,0,0,0⟩,[],none,none⟩)
      | .encode=>
        match a.last with
        | none=>stop a .missingFeedback
        | some old=>
          if a.outgoing.isSome || a.incoming.isSome || a.pending.isSome then stop a .fullBuffer
          else if a.stocks.controller.val<2 then stop a .insolvent
          else
            let chosen:=c.policy.choose old
            pay a 0 (fun v=>.call
              ⟨{v with requested:=some chosen.1},.encode,chosen.1,
                ⟨1+chosen.2,1,0,0,0,0⟩,some old,some chosen.1⟩)
      | .forward=>
        match a.outgoing with
        | none=>stop a .missingMessage
        | some b=>
          if b.delivered || b.tag != a.tag || b.age.val==0 || !b.credit then stop a .wrongMessage
          else if a.incoming.isSome then stop a .fullBuffer
          else pay a 1 (fun v=>.call ⟨v,.forward,b.bit,⟨1,1,0,0,0,0⟩,none,none⟩)
      | .plant=>
        match a.outgoing with
        | none=>stop a .missingMessage
        | some b=>
          if !b.delivered || b.tag != a.tag || b.age.val==0 || !b.credit then stop a .wrongMessage
          else if a.incoming.isSome then stop a .fullBuffer
          else if a.stocks.plant.val != 0 then stop a .creditOverflow
          else
            let received:={a with outgoing:=none,stocks:={a.stocks with plant:=1}}
            pay received 2 (fun v=>.call ⟨v,.plant,b.bit,⟨1,1,0,0,1,0⟩,none,none⟩)
      | .backward=>
        match a.incoming with
        | none=>stop a .missingMessage
        | some b=>
          if b.returned || b.tag != a.tag || b.age.val==0 then stop a .wrongMessage
          else pay a 3 (fun v=>.call ⟨v,.backward,b.bit,⟨1,1,0,0,0,0⟩,none,none⟩)
      | .ack=>
        match a.incoming with
        | none=>stop a .missingMessage
        | some b=>
          if !b.returned || b.tag != a.tag || b.age.val==0 then stop a .wrongMessage
          else pay {a with incoming:=none} 0 (fun v=>.call ⟨v,.ack,b.bit,⟨1,1,0,0,0,0⟩,none,none⟩)
      | .commit=>
        match a.pending with
        | none=>stop a .missingAck
        | some b=>
          if a.outgoing.isSome || a.incoming.isSome then stop a .fullBuffer
          else match a.controller with
          | none=>stop a .wrongMessage
          | some x=>
            if C1.Laboratory.waiting x || (x.val/2)%2 != b.val then stop a .wrongMessage
            else pay a 0 (fun v=>.done
              ⟨{v with last:=some b,pending:=none,requested:=none,tag:= !v.tag,phase:=.fund},
                ⟨2,1,0,0,0,1⟩,[],none,none⟩)

 def nativePhase : Phase → C1.Protocol.Phase
   | .encode=>.encode | .forward=>.forward | .plant=>.plant | .backward=>.backward | .ack=>.ack
   | .fund=>.encode | .commit=>.ack

 def finishNative (p : Prepared) (v : Native.View) : StepResult :=
   let d:={p.cost with work:=p.cost.work+v.work}
   let a:={p.live with controller:=v.controller,plant:=v.plant,forward:=v.forward,backward:=v.backward}
   let result:= match v.used with
   | none=>({a with fault:=some (.network .invalidBoundary)},d)
   | some used=>
     let a:={a with used:=used}
     match v.fault with
     | some f=>({a with fault:=some (.native f)},d)
     | none=>match v.output with
       | none=>({a with fault:=some (.network .invalidBoundary)},d)
       | some b=>match p.phase with
         | .encode=>
           if h:a.stocks.controller.val>0 then
             let controller : Fin 14 := ⟨a.stocks.controller.val-1, by omega⟩
             let stocks : Stocks := { a.stocks with controller := controller }
             let outgoing : ForwardSlot := ⟨false, b, a.tag, true, 0⟩
             ({a with stocks:=stocks,outgoing:=some outgoing,phase:=.forward},
               {d with senderToBuffer:=1})
           else ({a with fault:=some (.network .insolvent)},d)
         | .forward=>
           let outgoing := a.outgoing.map
             (fun (z : ForwardSlot)=>{z with delivered:=true,bit:=b})
           ({a with outgoing:=outgoing,phase:=.plant},d)
         | .plant=>({a with incoming:=some ⟨false,b,a.tag,0⟩,phase:=.backward},d)
         | .backward=>
           let incoming := a.incoming.map
             (fun (z : ReturnSlot)=>{z with returned:=true,bit:=b})
           ({a with incoming:=incoming,phase:=.ack},d)
         | .ack=>({a with pending:=some b,phase:=.commit},d)
         | _=>({a with fault:=some (.network .invalidBoundary)},d)
   ⟨result.1,result.2,[],p.policyInput,p.policyOutput⟩

 def stepAt (c : Config) (s : Live) (m : Move) (tick : Nat) (provider : Provider) : StepResult :=
   match prepare c s m with
   | .done r=>r
   | .call p=>
     let native:=Native.invoke c.native p.live (nativePhase p.phase) p.input tick provider
     {finishNative p (Native.view native) with native:=native.2.1}

 theorem finish_keeps_old_feedback (p : Prepared) (v : Native.View) :
    (finishNative p v).next.last=p.live.last := by
   cases hu : v.used with
   | none => simp [finishNative, hu]
   | some used =>
       cases hf : v.fault with
       | some fault => simp [finishNative, hu, hf]
       | none =>
           cases ho : v.output with
           | none => simp [finishNative, hu, hf, ho]
           | some output =>
               cases hp : p.phase <;> simp [finishNative, hu, hf, ho, hp]
               all_goals split <;> rfl

 private inductive Preparation.KeepsLast : Preparation → Option (Fin 2) → Prop
   | done (h : r.next.last = last) : KeepsLast (.done r) last
   | call (h : p.live.last = last) : KeepsLast (.call p) last

 @[simp] private theorem Preparation.keepsLast_done :
    KeepsLast (.done r) last ↔ r.next.last = last := by
   constructor
   · intro h; cases h; assumption
   · exact KeepsLast.done

 @[simp] private theorem Preparation.keepsLast_call :
    KeepsLast (.call p) last ↔ p.live.last = last := by
   constructor
   · intro h; cases h; assumption
   · exact KeepsLast.call

 private theorem prepare_keeps_last (c : Config) (s : Live) (m : Move)
    (h : s.phase ≠ .commit) : Preparation.KeepsLast (prepare c s m) s.last := by
   unfold prepare
   split
   · simp
   split
   · simp [stop]
   split
   · simp [stop]
   cases m with
   | wait =>
       simp only
       unfold pay
       split <;> simp [stop, aged]
   | serve =>
       simp only
       have hphase : (aged s).phase = s.phase := rfl
       cases hs : s.phase
       all_goals rw [hphase, hs]
       all_goals simp_all only
       all_goals simp [aged, pay, stop]
       all_goals try contradiction
       all_goals repeat' split
       all_goals simp_all only [Preparation.keepsLast_done,
         Preparation.keepsLast_call]

 theorem C2_T1_read_before_write (c : Config) (s : Live) (m : Move) (tick : Nat) (provider : Provider)
    (h:s.phase≠.commit) : (stepAt c s m tick provider).next.last=s.last := by
   have hk := prepare_keeps_last c s m h
   cases hp : prepare c s m with
   | done r =>
       rw [hp] at hk
       have hk' : r.next.last = s.last := Preparation.keepsLast_done.mp hk
       simpa [stepAt, hp] using hk'
   | call p =>
       rw [hp] at hk
       have hk' : p.live.last = s.last := Preparation.keepsLast_call.mp hk
       simpa [stepAt, hp] using (finish_keeps_old_feedback p _).trans hk'

 theorem C2_T1_no_call_after_stop (c : Config) (s : Live) (m : Move) (t : Nat) (provider : Provider)
    (h:s.fault.isSome=true) :
    stepAt c s m t provider=⟨s,⟨0,0,0,0,0,0⟩,[],none,none⟩ := by
   simp [stepAt,prepare,h]

/-- The selected finite transition literally executes the actual C1 call at a
representative source time. The next theorem justifies that representative. -/
 def selected (c : Config) (s : Live) (m : Move) (answer : Key → Option Nat) : Live :=
   (stepAt c s m 0 (fun k _=>answer k)).next

 theorem C2_T1_stationary_step (c : Config) (s : Live) (m : Move) (tick : Nat) (answer : Key → Option Nat) :
    (stepAt c s m tick (fun k _=>answer k)).next=selected c s m answer := by
   cases hp:prepare c s m with
   | done r => simp [selected, stepAt, hp]
   | call p =>
       simp only [selected, stepAt, hp]
       rw [Native.C2_T1_native_stationary]

 theorem C2_T1_stationary_work (c : Config) (s : Live) (m : Move) (tick : Nat) (answer : Key → Option Nat) :
    (stepAt c s m tick (fun k _=>answer k)).delta=(stepAt c s m 0 (fun k _=>answer k)).delta := by
   cases hp:prepare c s m with
   | done r => simp [stepAt, hp]
   | call p =>
       simp only [stepAt, hp]
       rw [Native.C2_T1_native_stationary]

end C2
