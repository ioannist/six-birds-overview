import C2.Control.NativeTable

/-! A proper analytical invariant of the actual clean C2 coordinator.
The resource thresholds are present-state arithmetic, not solver membership.
Source/refill premises here are the existing explicit canonical experiment;
the later resource telescope and external authentication are not assumed proved. -/
namespace C2.Control.Laboratory
open C1 C1.Execution C1.FiniteLaw

 def reserve : C2.Phase → Nat
  | .fund=>1 | .encode=>11 | .forward=>8 | .plant=>7
  | .backward=>6 | .ack=>5 | .commit=>3
 def gapValue (s : C2.Live) : Nat := if s.gap then 1 else 0
 def ageBound (p : C2.Phase) (g : Nat) : Nat :=
   match p with | .forward | .backward=>g | _=>2+g

 def Funded (p : C2.Policy) (s : C2.Live) : Prop :=
   C2.Safety.Safe (canonical p) s ∧ s.used=.empty ∧ s.stocks.plant=0 ∧
   reserve s.phase≤s.stocks.controller.val+gapValue s ∧
   (s.phase=.encode ∨ s.phase=.forward → s.stocks.forward=1) ∧
   (s.phase=.encode ∨ s.phase=.forward ∨ s.phase=.plant ∨ s.phase=.backward → s.stocks.backward=1) ∧
   (∀ b,s.outgoing=some b → b.age.val≤ageBound s.phase (gapValue s)) ∧
   (∀ b,s.incoming=some b → b.age.val≤ageBound s.phase (gapValue s))
 instance (p : C2.Policy) (s : C2.Live) : Decidable (Funded p s) := by
   unfold Funded; infer_instance

 theorem native_only_ports (p : C2.Policy) (s : C2.Live) (cs : Fin 8) (ps : Fin 4)
    (hc:s.controller=some cs) (hp:s.plant=some ps)
    (hf:s.forward=some 0) (hb:s.backward=some 0) (hu:s.used=.empty)
    (ph : C1.Protocol.Phase) (b : Fin 2) (t : Fin 4) :
    shape (C2.Native.view (C2.Native.invoke (canonical p).native s ph b 0 (fun k _=>answers t k)))=
       expectedNative ph cs ps b t := by
   have he:C2.Native.embed s 0=C2.Native.embed (shell cs ps) 0 := by
     simp [C2.Native.embed,shell,hc,hp,hf,hb,hu]
   simpa only [C2.Native.invoke,canonical,he] using C2_T3_native_finite_table ph cs ps b t

 theorem no_stale_invariant (p : C2.Policy) (s : C2.Live) (h:Funded p s) : C2.stale s=false := by
   have bound : ageBound s.phase (gapValue s) ≤ 3 := by
     cases hp:s.phase <;> cases hg:s.gap <;> simp [ageBound,gapValue,hp,hg]
   have ho : ∀ b,s.outgoing=some b → b.age.val<4 := by
     intro b hb
     have hh:=h.2.2.2.2.2.2.1 b hb
     omega
   have hi : ∀ b,s.incoming=some b → b.age.val<4 := by
     intro b hb
     have hh:=h.2.2.2.2.2.2.2 b hb
     omega
   cases hout:s.outgoing <;> cases hin:s.incoming <;> simp_all [C2.stale]
   all_goals omega

set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

 theorem funded_wait (p : C2.Policy) (s : C2.Live) (t : Fin 4)
    (h:Funded p s) (ha:C2.allowed (C2.schedulerView s) .wait=true) :
    Funded p (C2.selected (canonical p) s .wait (answers t)) := by
   have hstale:=no_stale_invariant p s h
   rcases h with ⟨hs,hu,hplant,hres,hf,hb,ho,hi⟩
   have hstop:s.fault=none:=hs.1
   have hgap:s.gap=false := by
     simpa [C2.allowed,C2.schedulerView,hstop] using ha
   have hcontroller : 0<s.stocks.controller.val := by
     cases hphase:s.phase <;> simp [reserve,gapValue,hgap,hphase] at hres <;> omega
   cases hphase:s.phase <;> simp only [hphase] at hres hf hb ho hi
   all_goals cases hout:s.outgoing <;> cases hin:s.incoming
   all_goals simp_all (config := { maxSteps := 1000000 }) [Funded,C2.selected,C2.stepAt,
     C2.prepare,C2.aged,C2.pay,C2.Stocks.pay,C2.Stocks.get,C2.stop,
     C2.Safety.Safe,C2.Safety.phaseShape,C2.Safety.dueFunds,
     canonical,reserve,gapValue,ageBound,C2.allowed,C2.schedulerView]
   all_goals omega

 macro "solve_funded_serve_phase" "(" p:term ")" "(" s:term ")" "(" h:term ")"
     "(" t:term ")" "(" allowed:term ")" "(" hphase:term ")" : tactic => `(tactic|
   (have hstale:=no_stale_invariant $p $s $h
    rcases ($h) with ⟨hs,hu,hplant,hres,hf,hb,ho,hi⟩
    have hstop:($s).fault=none:=hs.1
    obtain ⟨cs,ps,old,hcs,hps,hlast,hshape⟩:=hs.2.2.2.1
    have hforward:($s).forward=some 0 := by
      cases hf':($s).forward with
      | none=>have hh:=hs.2.1; simp [hf'] at hh
      | some f=>fin_cases f; simpa using hf'
    have hbackward:($s).backward=some 0 := by
      cases hb':($s).backward with
      | none=>have hh:=hs.2.2.1; simp [hb'] at hh
      | some b=>fin_cases b; simpa using hb'
    all_goals simp only [C2.selected,C2.stepAt,C2.prepare,hstop,Option.isSome_none,
      Bool.false_eq_true,if_false,($allowed),Bool.not_true,hstale,($hphase)]
    all_goals simp only [($hphase)] at hshape hres hf hb ho hi
    -- Enumerate one coordinate at a time and simplify between coordinates, so
    -- impossible phase shapes disappear before the next finite split.
    all_goals fin_cases cs
    all_goals simp [C2.Safety.phaseShape,C1.Laboratory.waiting] at hshape
    all_goals fin_cases ps
    all_goals simp [C2.Safety.phaseShape,C1.Laboratory.waiting] at hshape
    all_goals fin_cases old
    all_goals simp [C2.Safety.phaseShape,C1.Laboratory.waiting] at hshape
    all_goals simp_all (config := { maxSteps := 1000000 }) [C2.aged,C2.pay,C2.Stocks.pay,C2.Stocks.get,C2.stop,
      C2.Safety.Safe,C2.Safety.phaseShape,C2.Safety.dueFunds,
      Funded,canonical,reserve,gapValue,ageBound,C2.allowed,C2.schedulerView]
    all_goals simp_all only [exists_prop,and_true,true_and]
    all_goals repeat' (first | (rcases hshape with ⟨r,b,hshape⟩) | (split at hshape))
    all_goals split_ifs at *
    all_goals have hn:=native_only_ports $p $s cs ps hcs hps hforward hbackward hu
    all_goals simp only [shape] at hn
    all_goals simp_all (config := { maxSteps := 1000000 }) [C2.finishNative,C2.nativePhase,
      expectedNative,C1.Protocol.Model.choose]
    all_goals rcases ($t) with ⟨tv,htv⟩ <;> interval_cases tv
    all_goals simp_all (config := { maxSteps := 1000000 }) [C1.Laboratory.plantCode,C1.Laboratory.controllerCode,C1.Laboratory.plantRow,
      C1.Laboratory.controllerMeaning,C1.Laboratory.waiting,C1.Laboratory.packController,
      C1.Laboratory.lastAck,C1.Laboratory.lastCommand,C1.Laboratory.output,
      C1.Laboratory.visible,C1.Laboratory.hidden,C1.Laboratory.packPlant,C1.Laboratory.threshold,
      C1.Table.row,C1.Table.tabulate,C1.address,B2.Stored.V.get_tabulate,B2.Stored.V.get,B2.Stored.V.tabulate,
      B2.Stored.V.probe,C1.Weighted.select,C1.Weighted.total,C1.selectProbe,
      C1.BridgeExamples.clean,C1.BridgeExamples.rawClean,C1.BridgeExamples.cleanRow,
      C1.BridgeExamples.pass,C1.BridgeExamples.rawPass,C1.BridgeExamples.left,
      C1.BridgeExamples.right,C1.BridgeExamples.good,C1.BridgeExamples.bad,C1.BridgeExamples.randomKey,
      C1.Protocol.Refinement.plantKey,C1.Mediation.Stored.selected,C1.Mediation.RawTable.row,
      C1.Mediation.RawTable.span,C1.Mediation.Selected.deliveredRow,C1.Mediation.decodeProbe,
      C1.Mediation.decode,C1.Mediation.mapRow,C1.Mediation.mapCells,C1.Weighted.Row.point,answers,
      C2.Policy.choose,C2.policy_probe_exact]
    all_goals omega))

 private theorem funded_serve_fund (p : C2.Policy) (s : C2.Live) (t : Fin 4)
    (h:Funded p s) (allowed:C2.allowed (C2.schedulerView s) .serve=true)
    (hphase:s.phase=.fund) : Funded p (C2.selected (canonical p) s .serve (answers t)) := by
   have hstale:=no_stale_invariant p s h
   rcases h with ⟨hs,hu,hplant,hres,hf,hb,ho,hi⟩
   have hstop:s.fault=none:=hs.1
   obtain ⟨cs,ps,old,hcs,hps,hlast,hshape⟩:=hs.2.2.2.1
   simp only [hphase] at hres hf hb ho hi
   simp only [C2.Safety.phaseShape,hphase] at hshape
   simp_all (config := { maxSteps := 1000000 }) [Funded,C2.selected,C2.stepAt,C2.prepare,
     C2.aged,C2.pay,C2.Stocks.pay,C2.Stocks.get,C2.stop,C2.Safety.Safe,
     C2.Safety.phaseShape,C2.Safety.dueFunds,canonical,reserve,gapValue,ageBound,
     C2.allowed,C2.schedulerView]

 private theorem funded_serve_encode (p : C2.Policy) (s : C2.Live) (t : Fin 4)
    (h:Funded p s) (allowed:C2.allowed (C2.schedulerView s) .serve=true)
    (hphase:s.phase=.encode) : Funded p (C2.selected (canonical p) s .serve (answers t)) := by
   have hstale:=no_stale_invariant p s h
   rcases h with ⟨hs,hu,hplant,hres,hf,hb,ho,hi⟩
   have hstop:s.fault=none:=hs.1
   obtain ⟨cs,ps,old,hcs,hps,hlast,hshape⟩:=hs.2.2.2.1
   have hforward:s.forward=some 0 := by
     cases hf':s.forward with
     | none=>have hh:=hs.2.1; simp [hf'] at hh
     | some f=>fin_cases f; simpa using hf'
   have hbackward:s.backward=some 0 := by
     cases hb':s.backward with
     | none=>have hh:=hs.2.2.1; simp [hb'] at hh
     | some b=>fin_cases b; simpa using hb'
   simp only [hphase] at hres hf hb ho hi
   have hwait : C1.Laboratory.waiting cs=false := by
     have hh:=hshape
     simp [C2.Safety.phaseShape,hphase] at hh
     exact hh.1
   generalize hchosen:(p.choose old).1=chosen
   have hn:=native_only_ports p s cs ps hcs hps hforward hbackward hu C1.Protocol.Phase.encode chosen t
   rw [expectedNative_encode cs ps chosen t hwait] at hn
   simp only [shape,expectedEncode] at hn
   have hshape':=hshape
   simp [C2.Safety.phaseShape,hphase] at hshape'
   rcases hshape' with ⟨_,hack,hplantState,hreq,hpending,hout,hin⟩
   rcases encode_controller_facts cs chosen old hack with
     ⟨hnewwait,hnewcommand,hnewack⟩
   have hctrl : 2≤s.stocks.controller.val := by
     cases hg:s.gap <;> simp [reserve,gapValue,hg] at hres <;> omega
   have hnotlt : ¬ s.stocks.controller.val<2 := by omega
   have hpos : 0<s.stocks.controller.val := by omega
   have hfinishpos : 1<s.stocks.controller.val := by omega
   let a := C2.aged s
   let clean : C2.Live := { a with gap:=false }
   let paidStocks : C2.Stocks :=
     { clean.stocks with controller:=⟨s.stocks.controller.val-1,by omega⟩ }
   let live : C2.Live := { clean with stocks:=paidStocks,requested:=some chosen }
   let prep : C2.Prepared :=
     {live:=live,phase:=.encode,input:=chosen,
      cost:=⟨1+(p.choose old).2,1,0,0,0,0⟩,
      policyInput:=some old,policyOutput:=some chosen}
   have hp : C2.prepare (canonical p) s .serve=.call prep := by
     simp [C2.prepare,canonical,hstop,allowed,hstale,hphase,hout,hin,hpending,
       hlast,hnotlt,hpos,hchosen,C2.aged,C2.pay,C2.Stocks.pay,C2.Stocks.get,
       a,clean,paidStocks,live,prep]
   have hembed : C2.Native.embed live 0=C2.Native.embed s 0 := by
     simp [live,paidStocks,clean,a,C2.Native.embed,C2.aged,hcs,hps,hforward,hbackward,hu]
   have hv : shape (C2.Native.view (C2.Native.invoke (canonical p).native
       live .encode chosen 0 (fun k _=>answers t k)))=
       shape (encodeView cs ps chosen) := by
     rw [show C2.Native.invoke (canonical p).native live .encode chosen 0
         (fun k _=>answers t k)=
         C2.Native.invoke (canonical p).native s .encode chosen 0
           (fun k _=>answers t k) by
       simp [C2.Native.invoke,hembed]]
     exact hn.trans (shape_encodeView cs ps chosen).symm
   have hsel:=selected_of_call_shape (canonical p) s .serve (answers t)
     prep (encodeView cs ps chosen) hp hv
   rw [hsel]
   clear hsel hv hp hembed hn
   cases hg:s.gap
   fin_cases chosen
   all_goals fin_cases old
   all_goals simp_all (config := { maxSteps := 1000000 }) [Funded,C2.finishNative,encodeView,
     C2.Safety.Safe,C2.Safety.phaseShape,C2.Safety.dueFunds,canonical,reserve,gapValue,
     ageBound,C2.aged,prep,live,paidStocks,clean,a]
   all_goals omega

 private theorem funded_serve_forward (p : C2.Policy) (s : C2.Live) (t : Fin 4)
    (h:Funded p s) (allowed:C2.allowed (C2.schedulerView s) .serve=true)
    (hphase:s.phase=.forward) : Funded p (C2.selected (canonical p) s .serve (answers t)) := by
   have hstale:=no_stale_invariant p s h
   rcases h with ⟨hs,hu,hplant,hres,hf,hb,ho,hi⟩
   have hstop:s.fault=none:=hs.1
   obtain ⟨cs,ps,old,hcs,hps,hlast,hshape⟩:=hs.2.2.2.1
   rcases hs.2.2.2.2 with ⟨houtSafe,hinSafe,_⟩
   have hforward:s.forward=some 0 := by
     cases hf':s.forward with
     | none=>have hh:=hs.2.1; simp [hf'] at hh
     | some f=>fin_cases f; simpa using hf'
   have hbackward:s.backward=some 0 := by
     cases hb':s.backward with
     | none=>have hh:=hs.2.2.1; simp [hb'] at hh
     | some b=>fin_cases b; simpa using hb'
   simp only [hphase] at hres hf hb ho hi
   simp only [C2.Safety.phaseShape,hphase] at hshape
   obtain ⟨requested,slot,hshape⟩:=hshape
   have hreq:=hshape.1
   have hcommand:=hshape.2.1
   have hwait:=hshape.2.2.1
   have hack:=hshape.2.2.2.1
   have hplantState:=hshape.2.2.2.2.1
   have hout:=hshape.2.2.2.2.2.1
   have hdelivered:=hshape.2.2.2.2.2.2.1
   have hbit:=hshape.2.2.2.2.2.2.2.1
   have hpending:=hshape.2.2.2.2.2.2.2.2.1
   have hin:=hshape.2.2.2.2.2.2.2.2.2
   have hslotSafe:=houtSafe slot hout
   have hforwardStock : s.stocks.forward=1 := by apply hf; simp
   have hinput : slot.bit.val=1-cs.val/4 := by omega
   have hn:=native_only_ports p s cs ps hcs hps hforward hbackward hu
     C1.Protocol.Phase.forward slot.bit t
   rw [expectedNative_forward cs ps slot.bit t hwait hinput] at hn
   simp only [shape,expectedForward] at hn
   let a:=C2.aged s
   let clean : C2.Live := {a with gap:=false}
   let paidStocks : C2.Stocks := {clean.stocks with forward:=0}
   let live : C2.Live := {clean with stocks:=paidStocks}
   let prep : C2.Prepared :=
     {live:=live,phase:=.forward,input:=slot.bit,cost:=⟨1,1,0,0,0,0⟩}
   have hp : C2.prepare (canonical p) s .serve=.call prep := by
     simp [C2.prepare,canonical,hstop,allowed,hstale,hphase,hout,hin,hdelivered,
       hslotSafe,hforwardStock,C2.aged,C2.pay,C2.Stocks.pay,C2.Stocks.get,
       a,clean,paidStocks,live,prep]
   have hembed : C2.Native.embed live 0=C2.Native.embed s 0 := by
     simp [live,clean,a,C2.Native.embed,C2.aged,hcs,hps,hforward,hbackward,hu]
   have hv : shape (C2.Native.view (C2.Native.invoke (canonical p).native
       live .forward slot.bit 0 (fun k _=>answers t k)))=
       shape (forwardView cs ps) := by
     rw [show C2.Native.invoke (canonical p).native live .forward slot.bit 0
         (fun k _=>answers t k)=
         C2.Native.invoke (canonical p).native s .forward slot.bit 0
           (fun k _=>answers t k) by simp [C2.Native.invoke,hembed]]
     exact hn.trans (shape_forwardView cs ps).symm
   have hsel:=selected_of_call_shape (canonical p) s .serve (answers t)
     prep (forwardView cs ps) hp hv
   rw [hsel]
   clear hsel hv hp hembed hn
   cases hg:s.gap
   all_goals fin_cases old
   all_goals simp_all (config := { maxSteps := 1000000 }) [Funded,C2.finishNative,
     forwardView,C2.Safety.Safe,C2.Safety.phaseShape,C2.Safety.dueFunds,reserve,
     gapValue,ageBound,C2.aged,prep,live,paidStocks,clean,a]
   all_goals omega

 private theorem funded_serve_plant (p : C2.Policy) (s : C2.Live) (t : Fin 4)
    (h:Funded p s) (allowed:C2.allowed (C2.schedulerView s) .serve=true)
    (hphase:s.phase=.plant) : Funded p (C2.selected (canonical p) s .serve (answers t)) := by
   have hstale:=no_stale_invariant p s h
   rcases h with ⟨hs,hu,hplant,hres,hf,hb,ho,hi⟩
   have hstop:s.fault=none:=hs.1
   obtain ⟨cs,ps,old,hcs,hps,hlast,hshape⟩:=hs.2.2.2.1
   rcases hs.2.2.2.2 with ⟨houtSafe,hinSafe,_⟩
   have hforward:s.forward=some 0 := by
     cases hf':s.forward with
     | none=>have hh:=hs.2.1; simp [hf'] at hh
     | some f=>fin_cases f; simpa using hf'
   have hbackward:s.backward=some 0 := by
     cases hb':s.backward with
     | none=>have hh:=hs.2.2.1; simp [hb'] at hh
     | some b=>fin_cases b; simpa using hb'
   simp only [hphase] at hres hf hb ho hi
   simp only [C2.Safety.phaseShape,hphase] at hshape
   obtain ⟨requested,slot,hshape⟩:=hshape
   rcases hshape with ⟨hreq,hcommand,hwait,hack,hplantState,hout,hdelivered,
     hpending,hin⟩
   have hslotSafe:=houtSafe slot hout
   have hcoherence : ps.val/2=cs.val/2%2 := by omega
   have houtState:=plantOutput_state cs ps slot.bit t hwait hcoherence
   have hn:=native_only_ports p s cs ps hcs hps hforward hbackward hu
     C1.Protocol.Phase.plant slot.bit t
   rw [expectedNative_plant cs ps slot.bit t hwait hcoherence] at hn
   simp only [shape,expectedPlant] at hn
   let a:=C2.aged s
   let clean : C2.Live := {a with gap:=false}
   let paidStocks : C2.Stocks := {clean.stocks with plant:=0}
   let live : C2.Live := {clean with outgoing:=none,stocks:=paidStocks}
   let prep : C2.Prepared :=
     {live:=live,phase:=.plant,input:=slot.bit,cost:=⟨1,1,0,0,1,0⟩}
   have hp : C2.prepare (canonical p) s .serve=.call prep := by
     simp [C2.prepare,hstop,allowed,hstale,hphase,hout,hin,hdelivered,hslotSafe,
       hplant,C2.aged,C2.pay,C2.Stocks.pay,C2.Stocks.get,
       a,clean,paidStocks,live,prep]
   have hembed : C2.Native.embed live 0=C2.Native.embed s 0 := by
     simp [live,clean,a,C2.Native.embed,C2.aged,hcs,hps,hforward,hbackward,hu]
   have hv : shape (C2.Native.view (C2.Native.invoke (canonical p).native
       live .plant slot.bit 0 (fun k _=>answers t k)))=
       shape (plantView cs ps slot.bit t) := by
     rw [show C2.Native.invoke (canonical p).native live .plant slot.bit 0
         (fun k _=>answers t k)=
         C2.Native.invoke (canonical p).native s .plant slot.bit 0
           (fun k _=>answers t k) by simp [C2.Native.invoke,hembed]]
     exact hn.trans (shape_plantView cs ps slot.bit t).symm
   have hsel:=selected_of_call_shape (canonical p) s .serve (answers t)
     prep (plantView cs ps slot.bit t) hp hv
   rw [hsel]
   clear hsel hv hp hembed hn
   cases hg:s.gap
   all_goals fin_cases old
   all_goals simp_all (config := { maxSteps := 1000000 }) [Funded,C2.finishNative,
     plantView,C2.Safety.Safe,C2.Safety.phaseShape,C2.Safety.dueFunds,reserve,
     gapValue,ageBound,C2.aged,prep,live,paidStocks,clean,a]
   all_goals omega

 private theorem funded_serve_backward (p : C2.Policy) (s : C2.Live) (t : Fin 4)
    (h:Funded p s) (allowed:C2.allowed (C2.schedulerView s) .serve=true)
    (hphase:s.phase=.backward) : Funded p (C2.selected (canonical p) s .serve (answers t)) := by
   have hstale:=no_stale_invariant p s h
   rcases h with ⟨hs,hu,hplant,hres,hf,hb,ho,hi⟩
   have hstop:s.fault=none:=hs.1
   obtain ⟨cs,ps,old,hcs,hps,hlast,hshape⟩:=hs.2.2.2.1
   rcases hs.2.2.2.2 with ⟨houtSafe,hinSafe,_⟩
   have hforward:s.forward=some 0 := by
     cases hf':s.forward with
     | none=>have hh:=hs.2.1; simp [hf'] at hh
     | some f=>fin_cases f; simpa using hf'
   have hbackward:s.backward=some 0 := by
     cases hb':s.backward with
     | none=>have hh:=hs.2.2.1; simp [hb'] at hh
     | some b=>fin_cases b; simpa using hb'
   simp only [hphase] at hres hf hb ho hi
   simp only [C2.Safety.phaseShape,hphase,Bool.false_eq] at hshape
   obtain ⟨requested,slot,hreq,hcommand,hwait,hack,hout,hin,hbit,hreturned,
     hpending⟩:=hshape
   have hslotSafe:=hinSafe slot hin
   have hbackwardStock : s.stocks.backward=1 := by apply hb; simp
   have hn:=native_only_ports p s cs ps hcs hps hforward hbackward hu
     C1.Protocol.Phase.backward slot.bit t
   rw [expectedNative_backward cs ps slot.bit t hwait hbit] at hn
   simp only [shape,expectedTransport] at hn
   let a:=C2.aged s
   let clean : C2.Live := {a with gap:=false}
   let paidStocks : C2.Stocks := {clean.stocks with backward:=0}
   let live : C2.Live := {clean with stocks:=paidStocks}
   let prep : C2.Prepared :=
     {live:=live,phase:=.backward,input:=slot.bit,cost:=⟨1,1,0,0,0,0⟩}
   have hp : C2.prepare (canonical p) s .serve=.call prep := by
     simp [C2.prepare,hstop,allowed,hstale,hphase,hin,hreturned,hslotSafe,
       hbackwardStock,C2.aged,C2.pay,C2.Stocks.pay,C2.Stocks.get,
       a,clean,paidStocks,live,prep]
   have hembed : C2.Native.embed live 0=C2.Native.embed s 0 := by
     simp [live,clean,a,C2.Native.embed,C2.aged,hcs,hps,hforward,hbackward,hu]
   have hv : shape (C2.Native.view (C2.Native.invoke (canonical p).native
       live .backward slot.bit 0 (fun k _=>answers t k)))=
       shape (transportView cs ps slot.bit) := by
     rw [show C2.Native.invoke (canonical p).native live .backward slot.bit 0
         (fun k _=>answers t k)=
         C2.Native.invoke (canonical p).native s .backward slot.bit 0
           (fun k _=>answers t k) by simp [C2.Native.invoke,hembed]]
     exact hn.trans (shape_transportView cs ps slot.bit).symm
   have hsel:=selected_of_call_shape (canonical p) s .serve (answers t)
     prep (transportView cs ps slot.bit) hp hv
   rw [hsel]
   clear hsel hv hp hembed hn
   cases hg:s.gap
   all_goals fin_cases old
   all_goals simp_all (config := { maxSteps := 1000000 }) [Funded,C2.finishNative,
     transportView,C2.Safety.Safe,C2.Safety.phaseShape,C2.Safety.dueFunds,reserve,
     gapValue,ageBound,C2.aged,prep,live,paidStocks,clean,a]
   all_goals omega

 private theorem funded_serve_ack (p : C2.Policy) (s : C2.Live) (t : Fin 4)
    (h:Funded p s) (allowed:C2.allowed (C2.schedulerView s) .serve=true)
    (hphase:s.phase=.ack) : Funded p (C2.selected (canonical p) s .serve (answers t)) := by
   have hstale:=no_stale_invariant p s h
   rcases h with ⟨hs,hu,hplant,hres,hf,hb,ho,hi⟩
   have hstop:s.fault=none:=hs.1
   obtain ⟨cs,ps,old,hcs,hps,hlast,hshape⟩:=hs.2.2.2.1
   rcases hs.2.2.2.2 with ⟨houtSafe,hinSafe,_⟩
   have hforward:s.forward=some 0 := by
     cases hf':s.forward with
     | none=>have hh:=hs.2.1; simp [hf'] at hh
     | some f=>fin_cases f; simpa using hf'
   have hbackward:s.backward=some 0 := by
     cases hb':s.backward with
     | none=>have hh:=hs.2.2.1; simp [hb'] at hh
     | some b=>fin_cases b; simpa using hb'
   simp only [hphase] at hres hf hb ho hi
   simp only [C2.Safety.phaseShape,hphase] at hshape
   obtain ⟨requested,slot,hreq,hcommand,hwait,hack,hout,hin,hbit,hreturned,
     hpending⟩:=hshape
   have hslotSafe:=hinSafe slot hin
   have hcontroller : 0<s.stocks.controller.val := by
     cases hg:s.gap <;> simp [reserve,gapValue,hg] at hres <;> omega
   rcases ackController_facts cs slot.bit hwait with
     ⟨hnewwait,hnewcommand,hnewack⟩
   have hn:=native_only_ports p s cs ps hcs hps hforward hbackward hu
     C1.Protocol.Phase.ack slot.bit t
   rw [expectedNative_ack cs ps slot.bit t hwait] at hn
   simp only [shape,expectedAck] at hn
   let a:=C2.aged s
   let clean : C2.Live := {a with gap:=false,incoming:=none}
   let paidStocks : C2.Stocks :=
     {clean.stocks with controller:=⟨s.stocks.controller.val-1,by omega⟩}
   let live : C2.Live := {clean with stocks:=paidStocks}
   let prep : C2.Prepared :=
     {live:=live,phase:=.ack,input:=slot.bit,cost:=⟨1,1,0,0,0,0⟩}
   have hp : C2.prepare (canonical p) s .serve=.call prep := by
     simp [C2.prepare,hstop,allowed,hstale,hphase,hin,hreturned,hslotSafe,hcontroller,
       C2.aged,C2.pay,C2.Stocks.pay,C2.Stocks.get,a,clean,paidStocks,live,prep]
   have hembed : C2.Native.embed live 0=C2.Native.embed s 0 := by
     simp [live,clean,a,C2.Native.embed,C2.aged,hcs,hps,hforward,hbackward,hu]
   have hv : shape (C2.Native.view (C2.Native.invoke (canonical p).native
       live .ack slot.bit 0 (fun k _=>answers t k)))=shape (ackView cs ps slot.bit) := by
     rw [show C2.Native.invoke (canonical p).native live .ack slot.bit 0
         (fun k _=>answers t k)=
         C2.Native.invoke (canonical p).native s .ack slot.bit 0
           (fun k _=>answers t k) by simp [C2.Native.invoke,hembed]]
     exact hn.trans (shape_ackView cs ps slot.bit).symm
   have hsel:=selected_of_call_shape (canonical p) s .serve (answers t)
     prep (ackView cs ps slot.bit) hp hv
   rw [hsel]
   clear hsel hv hp hembed hn
   cases hg:s.gap
   all_goals fin_cases old
   all_goals simp_all (config := { maxSteps := 1000000 }) [Funded,C2.finishNative,
     ackView,C2.Safety.Safe,C2.Safety.phaseShape,C2.Safety.dueFunds,reserve,
     gapValue,ageBound,C2.aged,prep,live,paidStocks,clean,a]
   all_goals omega

 private theorem funded_serve_commit (p : C2.Policy) (s : C2.Live) (t : Fin 4)
    (h:Funded p s) (allowed:C2.allowed (C2.schedulerView s) .serve=true)
    (hphase:s.phase=.commit) : Funded p (C2.selected (canonical p) s .serve (answers t)) := by
   have hstale:=no_stale_invariant p s h
   rcases h with ⟨hs,hu,hplant,hres,hf,hb,ho,hi⟩
   have hstop:s.fault=none:=hs.1
   obtain ⟨cs,ps,old,hcs,hps,hlast,hshape⟩:=hs.2.2.2.1
   simp only [hphase] at hres hf hb ho hi
   simp only [C2.Safety.phaseShape,hphase] at hshape
   cases hg:s.gap <;> fin_cases cs <;> fin_cases ps <;> fin_cases old
   all_goals simp [C1.Laboratory.waiting] at hshape
   all_goals simp_all (config := { maxSteps := 1000000 }) [Funded,C2.selected,C2.stepAt,C2.prepare,
     C2.aged,C2.pay,C2.Stocks.pay,C2.Stocks.get,C2.stop,C2.Safety.Safe,
     C2.Safety.phaseShape,C2.Safety.dueFunds,canonical,reserve,gapValue,ageBound,
     C2.allowed,C2.schedulerView,C1.Laboratory.waiting]
   all_goals omega

 theorem funded_serve (p : C2.Policy) (s : C2.Live) (t : Fin 4)
    (h:Funded p s) (allowed:C2.allowed (C2.schedulerView s) .serve=true) :
    Funded p (C2.selected (canonical p) s .serve (answers t)) := by
   cases hphase:s.phase
   · exact funded_serve_fund p s t h allowed hphase
   · exact funded_serve_encode p s t h allowed hphase
   · exact funded_serve_forward p s t h allowed hphase
   · exact funded_serve_plant p s t h allowed hphase
   · exact funded_serve_backward p s t h allowed hphase
   · exact funded_serve_ack p s t h allowed hphase
   · exact funded_serve_commit p s t h allowed hphase

/-- Native-table equalities are expanded only after the phase's input/stock
constraints are known. No hidden global state is used by Policy.choose. -/
 theorem C2_T3_funded_invariant_step (p : C2.Policy) (s : C2.Live) (m : C2.Move)
    (t : Fin 4) (h:Funded p s) (allowed:C2.allowed (C2.schedulerView s) m=true) :
    Funded p (C2.selected (canonical p) s m (answers t)) := by
   cases m with
   | wait=>exact funded_wait p s t h allowed
   | serve=>exact funded_serve p s t h allowed

set_option maxHeartbeats 200000
set_option maxRecDepth 1000

/-- Every finite valid ticket is an explicit atom, even at deterministic stages
where the actual runtime makes no private query; marginalization changes no law. -/
 def ticketLaw : Law (Key → Option Nat) where
   atoms:=[(answers 0,1/4),(answers 1,1/4),(answers 2,1/4),(answers 3,1/4)]
   nonnegative:=by intro a w h; simp at h; rcases h with h|h|h|h <;> rcases h with ⟨rfl,rfl⟩ <;> norm_num
   normalized:=by norm_num [expectAtoms]
 def rho (_ : C2.Move) (_ : C2.Live) := ticketLaw

 theorem ticket_atom (a : Key → Option Nat) (w : Rat) (h:(a,w)∈ticketLaw.atoms) :
    ∃ t:Fin 4,a=answers t := by
   simp [ticketLaw] at h
   rcases h with h|h|h|h
   · exact ⟨0,h.1⟩
   · exact ⟨1,h.1⟩
   · exact ⟨2,h.1⟩
   · exact ⟨3,h.1⟩

 theorem C2_T3_funded_postfixed (p : C2.Policy) :
    Postfixed (actualSystem (canonical p) rho) (Funded p) := by
   intro s hs
   refine ⟨by simpa [actualSystem] using hs.1,?_,?_⟩
   · intro hempty
     have hm:C2.Move.serve∈(actualSystem (canonical p) rho).moves s := by
       simp [actualSystem,C2.allowed,C2.schedulerView,hs.1.1]
     simp [hempty] at hm
   · intro m hm
     refine ⟨C2_T3_normalized_support_nonempty _,?_⟩
     intro u hu
     obtain ⟨a,w,ha,hw,he⟩:=(C2_T3_post_is_actual (canonical p) rho s u m).mp hu
     obtain ⟨t,rfl⟩:=ticket_atom a w ha
     have allowed:C2.allowed (C2.schedulerView s) m=true := by
       simpa [actualSystem] using (List.mem_filter.mp hm).2
     rw [←he]
     exact C2_T3_funded_invariant_step p s m t hs allowed

 theorem C2_T3_analytic_region_in_kernel (p : C2.Policy) (s : C2.Live) (h:Funded p s) :
    kernel (actualSystem (canonical p) rho) s=true :=
   C2_T3_kernel_greatest _ _ (C2_T3_funded_postfixed p) s h

 theorem C2_T3_actual_seed_funded : ∀ (ps : Fin 4) (seed : Fin 2) (ticket : Fin 4),
    Funded C2.complement (C2.«initialize» (canonical C2.complement) 0 ps (some seed) 0
      (fun k _=>answers ticket k)).final.live := by decide

 theorem seed_policy_irrelevant (p q : C2.Policy) (ps : Fin 4) (seed : Fin 2) (t : Fin 4) :
    (C2.«initialize» (canonical p) 0 ps (some seed) 0 (fun k _=>answers t k)).final.live=
    (C2.«initialize» (canonical q) 0 ps (some seed) 0 (fun k _=>answers t k)).final.live := rfl

 theorem funded_policy_irrelevant (p q : C2.Policy) (s : C2.Live) : Funded p s ↔ Funded q s := Iff.rfl

 theorem C2_T3_all_initialized_support (p : C2.Policy) (ps : Fin 4) (seed : Fin 2) (t : Fin 4) :
    kernel (actualSystem (canonical p) rho)
      (C2.«initialize» (canonical p) 0 ps (some seed) 0 (fun k _=>answers t k)).final.live=true := by
   apply C2_T3_analytic_region_in_kernel
   rw [seed_policy_irrelevant p C2.complement]
   exact (funded_policy_irrelevant C2.complement p _).mp (C2_T3_actual_seed_funded ps seed t)

 theorem C2_T3_proper_safe_kernel (p : C2.Policy) :
    (∃ s,kernel (actualSystem (canonical p) rho) s=true) ∧
    (∃ s,kernel (actualSystem (canonical p) rho) s=false) := by
   constructor
   · exact ⟨_,C2_T3_all_initialized_support p 0 0 0⟩
   · let s:C2.Live:={shell 0 0 with fault:=some (.network .missingSeed)}
     refine ⟨s,?_⟩
     cases hk:kernel (actualSystem (canonical p) rho) s with
     | false=>rfl
     | true=>
       have hs:=C2_T3_kernel_safe _ s hk
       simp [actualSystem,C2.Safety.Safe,s] at hs

end C2.Control.Laboratory
