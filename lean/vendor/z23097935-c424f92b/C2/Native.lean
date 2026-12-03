import C2.Interfaces

/-! The C2 service calls invoke C1's unchanged LOCAL call constructors, never
C1's externally requested word runner. Stationary projection retains the native
fault, all local private states, the ordered finite source account and work. -/
namespace C2.Native
open C1 Execution Protocol

structure Parameters where
  mode : Model.Mode := .clean
  once : Bool := false
  permitted : Bool := true
  installed : Bool := true
  returnPermitted : Bool := true

 def context (a : Parameters) : Context :=
   ⟨true,true,[⟨BridgeExamples.randomKey,a.permitted,a.installed,0,a.once⟩,
                ⟨Refinement.plantKey,a.permitted,a.installed,0,a.once⟩]⟩
 def config (a : Parameters) : Config 1 4 1 2 :=
   ⟨Model.forward a.mode,BridgeExamples.pass,context a,context a,context a,
    {context a with executionPermitted:=a.returnPermitted},
    [BridgeExamples.randomKey],[],Refinement.controllerKey,Refinement.plantKey⟩
 def embed (s : C2.Live) (tick : Nat) : State 1 1 :=
   ⟨s.controller,s.plant,s.forward,s.backward,tick,s.used.keys,none,0,0⟩

structure View where
  controller : Option (Fin 8)
  plant : Option (Fin 4)
  forward : Option (Fin 1)
  backward : Option (Fin 1)
  used : Option C2.Used
  fault : Option Failure
  output : Option (Fin 2)
  work : Nat
  deriving DecidableEq, Repr
 def view (r : Result 1 1) : View :=
   ⟨r.1.controller,r.1.plant,r.1.forward,r.1.backward,C2.Used.decode r.1.used,
     r.1.fault,r.2.2,r.1.work⟩
 private theorem view_ext {a b : View}
    (h1 : a.controller = b.controller) (h2 : a.plant = b.plant)
    (h3 : a.forward = b.forward) (h4 : a.backward = b.backward)
    (h5 : a.used = b.used) (h6 : a.fault = b.fault)
    (h7 : a.output = b.output) (h8 : a.work = b.work) : a = b := by
   cases a
   cases b
   simp_all
 def invoke (a : Parameters) (s : C2.Live) (ph : Protocol.Phase) (i : Fin 2)
    (tick : Nat) (p : Provider) : Result 1 1 := call (config a) p (embed s tick) ph i

/-- After erasing only the timestamp, the actual source gateway is stationary
when the resolved source is released at zero and answers match at the two calls. -/
 theorem gate_time (ctx : Context) (k : Key) (t : Nat) (used : List Key) (d : Nat)
    (p q : Provider) (hr:∀ s n,resolve k ctx.sources=(some s,n) → s.release=0)
    (ha:p k t=q k 0) :
    {gate ctx k t used d p with tick:=0}=gate ctx k 0 used d q := by
   unfold gate
   cases h:resolve k ctx.sources with
   | mk opt n =>
     cases opt with
     | none=>rfl
     | some src=>
       have hz:=hr src n h
       simp only [hz,Nat.not_lt_zero,Bool.false_eq_true,if_false,ha]
       by_cases hp : src.permitted = false <;>
         by_cases hi : src.installed = false <;>
         by_cases ho : src.once = true ∧ k ∈ used <;>
         simp [hp,hi,ho]

 theorem context_zero (a : Parameters) (k : Key) (s : Source) (n : Nat)
    (h:resolve k (context a).sources=(some s,n)) : s.release=0 := by
   simp only [context,resolve] at h
   split at h
   · cases h; rfl
   · split at h
     · cases h; rfl
     · simp at h

 private def localView (r : LocalResult n o) :=
   (r.value, r.postState, r.used, r.work)

 private theorem admittedInvoke_time (T : Table n i o) (ctx : Context) (key : Key)
    (x : Fin n) (u : Fin i) (tick : Nat) (used : List Key) (answer : Key → Option Nat)
    (hr : ∀ s visits, resolve key ctx.sources = (some s, visits) → s.release = 0) :
    localView (admittedInvoke T ctx key x u tick used (fun k _ => answer k)) =
      localView (admittedInvoke T ctx key x u 0 used (fun k _ => answer k)) := by
   unfold admittedInvoke
   split <;> try rfl
   split <;> try rfl
   unfold localView Execution.invoke
   simp only
   generalize hrow : T.rows.probe (address x u) = loaded
   rcases loaded with ⟨row, loadWork⟩
   by_cases hd : Weighted.total row.cells = 1
   · simp [hd]
   · have hg := gate_time ctx key tick used (Weighted.total row.cells)
       (fun k _ => answer k) (fun k _ => answer k) hr rfl
     have ha : (gate ctx key tick used (Weighted.total row.cells)
         (fun k _ => answer k)).answer =
         (gate ctx key 0 used (Weighted.total row.cells) (fun k _ => answer k)).answer := by
       simpa using congrArg Query.answer hg
     have hf : (gate ctx key tick used (Weighted.total row.cells)
         (fun k _ => answer k)).fault =
         (gate ctx key 0 used (Weighted.total row.cells) (fun k _ => answer k)).fault := by
       simpa using congrArg Query.fault hg
     have hu : (gate ctx key tick used (Weighted.total row.cells)
         (fun k _ => answer k)).used =
         (gate ctx key 0 used (Weighted.total row.cells) (fun k _ => answer k)).used := by
       simpa using congrArg Query.used hg
     have hc : (gate ctx key tick used (Weighted.total row.cells)
         (fun k _ => answer k)).checks =
         (gate ctx key 0 used (Weighted.total row.cells) (fun k _ => answer k)).checks := by
       simpa using congrArg Query.checks hg
     simp only [hd, if_false]
     rw [ha, hf, hu, hc]

 private def mediatorView (r : Mediation.RunResult n i) :=
   (r.value, r.used, r.work)

 private theorem mediationInvoke_time (B : Mediation.Stored n o m i) (ctx : Context)
    (allow : List Key) (z : Fin n) (u : Fin o) (tick : Nat) (used : List Key)
    (answer : Key → Option Nat)
    (hr : ∀ s visits, resolve B.key ctx.sources = (some s, visits) → s.release = 0) :
    mediatorView (Mediation.invoke B ctx allow z u tick used (fun k _ => answer k)) =
      mediatorView (Mediation.invoke B ctx allow z u 0 used (fun k _ => answer k)) := by
   unfold mediatorView Mediation.invoke
   simp only
   generalize hload : B.table.rows.probe (address z u) = loaded
   rcases loaded with ⟨row, loadWork⟩
   by_cases hd : Weighted.total row.cells = 1
   · simp [hd]
   · by_cases hk : B.key ∈ allow
     · have hg := gate_time ctx B.key tick used (Weighted.total row.cells)
         (fun k _ => answer k) (fun k _ => answer k) hr rfl
       have ha : (gate ctx B.key tick used (Weighted.total row.cells)
           (fun k _ => answer k)).answer =
           (gate ctx B.key 0 used (Weighted.total row.cells) (fun k _ => answer k)).answer := by
         simpa using congrArg Query.answer hg
       have hf : (gate ctx B.key tick used (Weighted.total row.cells)
           (fun k _ => answer k)).fault =
           (gate ctx B.key 0 used (Weighted.total row.cells) (fun k _ => answer k)).fault := by
         simpa using congrArg Query.fault hg
       have hu : (gate ctx B.key tick used (Weighted.total row.cells)
           (fun k _ => answer k)).used =
           (gate ctx B.key 0 used (Weighted.total row.cells) (fun k _ => answer k)).used := by
         simpa using congrArg Query.used hg
       have hc : (gate ctx B.key tick used (Weighted.total row.cells)
           (fun k _ => answer k)).checks =
           (gate ctx B.key 0 used (Weighted.total row.cells) (fun k _ => answer k)).checks := by
         simpa using congrArg Query.checks hg
       simp only [hd, if_false, Access.read, hk, if_true, ha, hf, hu, hc]
       split <;> simp_all
       all_goals split <;> simp_all
     · simp [hd, Access.read, hk]

 private theorem executionInvoke_used (T : Table n i o) (ctx : Context)
    (key : Key) (x : Fin n) (u : Fin i) (tick : Nat) (used : List Key)
    (p : Provider) :
    (Execution.invoke T ctx key x u tick used p).used =
      if Weighted.total (T.row x u).cells = 1 then used
      else (gate ctx key tick used (Weighted.total (T.row x u).cells) p).used := by
   by_cases hd : Weighted.total (T.row x u).cells = 1
   · change Weighted.total (T.rows.get (address x u)).cells = 1 at hd
     simp [Execution.invoke, Table.row, B2.Stored.V.probe_value, hd]
   · change Weighted.total (T.rows.get (address x u)).cells ≠ 1 at hd
     simp [Execution.invoke, Table.row, B2.Stored.V.probe_value, hd]

 private theorem mediationInvoke_used (B : Mediation.Stored n o m i) (ctx : Context)
    (allow : List Key) (z : Fin n) (u : Fin o) (tick : Nat) (used : List Key)
    (p : Provider) :
    (Mediation.invoke B ctx allow z u tick used p).used =
      if Weighted.total (B.table.row z u).cells = 1 then used
      else (Access.read ctx allow B.key tick used
        (Weighted.total (B.table.row z u).cells) p).used := by
   by_cases hd : Weighted.total (B.table.row z u).cells = 1
   · change Weighted.total (B.table.rows.get (address z u)).cells = 1 at hd
     simp only [Mediation.invoke, Mediation.RawTable.row, B2.Stored.V.probe_value,
       hd, if_true]
     split <;> rfl
   · change Weighted.total (B.table.rows.get (address z u)).cells ≠ 1 at hd
     simp only [Mediation.invoke, Mediation.RawTable.row, B2.Stored.V.probe_value,
       hd, if_false]
     split
     · rfl
     · split <;> rfl

 private theorem admittedInvoke_unknown_used (T : Table n i o) (ctx : Context)
    (key : Key) (x : Fin n) (u : Fin i) (tick : Nat) (used : List Key)
    (p : Provider) (visits : Nat) (hr : resolve key ctx.sources = (none, visits)) :
   (admittedInvoke T ctx key x u tick used p).used = used := by
   unfold admittedInvoke
   split <;> try rfl
   split <;> try rfl
   rw [executionInvoke_used]
   split <;> simp_all [gate]

 private theorem mediationInvoke_blocked_used (B : Mediation.Stored n o m i)
    (ctx : Context) (allow : List Key) (z : Fin n) (u : Fin o) (tick : Nat)
    (used : List Key) (p : Provider) (hk : B.key ∉ allow) :
    (Mediation.invoke B ctx allow z u tick used p).used = used := by
   rw [mediationInvoke_used]
   split <;> simp_all [Access.read]

 private theorem gate_used_fresh (ctx : Context) (key : Key) (tick : Nat)
    (used : List Key) (d : Nat) (p : Provider) :
    (gate ctx key tick used d p).used = used ∨
      ((gate ctx key tick used d p).used = used ++ [key] ∧ key ∉ used) := by
   unfold gate
   generalize hr : resolve key ctx.sources = resolved
   rcases resolved with ⟨source, visits⟩
   cases source with
   | none => simp
   | some source =>
       by_cases hp : source.permitted = false
       · simp [hp]
       · by_cases hi : source.installed = false
         · simp [hp, hi]
         · by_cases ht : tick < source.release
           · simp [hp, hi, ht]
           · by_cases ho : source.once = true
             · by_cases hu : key ∈ used <;> simp [hp, hi, ht, ho, hu]
             · simp [hp, hi, ht, ho]

 private theorem gate_registered_account (a : Parameters) (key : Key)
    (hkey : key = BridgeExamples.randomKey ∨ key = Refinement.plantKey)
    (tick : Nat) (used : C2.Used) (d : Nat) (p : Provider) :
    (C2.Used.decode (gate (context a) key tick used.keys d p).used).isSome = true := by
   rcases gate_used_fresh (context a) key tick used.keys d p with h | ⟨h, fresh⟩
   · rw [h]
     simpa using congrArg Option.isSome (C2.C2_T1_used_roundtrip used)
   · rw [h]
     rcases hkey with rfl | rfl <;> cases used <;>
       simp [C2.Used.keys, C2.Used.decode, BridgeExamples.randomKey,
         Refinement.plantKey] at fresh ⊢

 private theorem mediationInvoke_random_account (B : Mediation.Stored n o m i)
    (hkey : B.key = BridgeExamples.randomKey) (a : Parameters) (z : Fin n)
    (u : Fin o) (tick : Nat) (used : C2.Used) (p : Provider) :
    (C2.Used.decode
      (Mediation.invoke B (context a) [BridgeExamples.randomKey]
        z u tick used.keys p).used).isSome = true := by
   rw [mediationInvoke_used]
   split
   · simpa using congrArg Option.isSome (C2.C2_T1_used_roundtrip used)
   · have hk : B.key ∈ [BridgeExamples.randomKey] := by simp [hkey]
     simp only [Access.read, hk, if_true]
     rw [hkey]
     exact gate_registered_account a BridgeExamples.randomKey (Or.inl rfl) tick used _ p

 private theorem admittedInvoke_registered_account (T : Table n i o) (a : Parameters)
    (key : Key) (hkey : key = BridgeExamples.randomKey ∨ key = Refinement.plantKey)
    (x : Fin n) (u : Fin i) (tick : Nat) (used : C2.Used) (p : Provider) :
    (C2.Used.decode
      (admittedInvoke T (context a) key x u tick used.keys p).used).isSome = true := by
   unfold admittedInvoke
   split
   · simpa using congrArg Option.isSome (C2.C2_T1_used_roundtrip used)
   · split
     · simpa using congrArg Option.isSome (C2.C2_T1_used_roundtrip used)
     · rw [executionInvoke_used]
       split
       · simpa using congrArg Option.isSome (C2.C2_T1_used_roundtrip used)
       · exact gate_registered_account a key hkey tick used _ p

/-- This forgets query stamps, not their answers or side effects. No uniform
randomness conclusion is inferred from a selected response function. -/
 theorem C2_T1_native_stationary (a : Parameters) (s : C2.Live)
    (ph : Protocol.Phase) (i : Fin 2) (tick : Nat) (answer : Key → Option Nat) :
    view (invoke a s ph i tick (fun k _=>answer k))=
    view (invoke a s ph i 0 (fun k _=>answer k)) := by
   cases ph with
   | encode =>
       cases hs : s.controller with
       | none => simp [invoke, call, controllerCall, Local.step, embed, hs, view]
       | some x =>
           have h := admittedInvoke_time Laboratory.controllerCode (context a)
             Refinement.controllerKey x (taggedInput false i) tick s.used.keys answer
             (context_zero a Refinement.controllerKey)
           simp only [localView, Prod.mk.injEq] at h
           simp [invoke, call, controllerCall, Local.step, embed, config, hs, view,
             h.1, h.2.1, h.2.2.1, h.2.2.2]
   | plant =>
       cases hs : s.plant with
       | none => simp [invoke, call, plantCall, Local.step, embed, hs, view]
       | some x =>
           have h := admittedInvoke_time Laboratory.plantCode (context a)
             Refinement.plantKey x i tick s.used.keys answer
             (context_zero a Refinement.plantKey)
           simp only [localView, Prod.mk.injEq] at h
           simp [invoke, call, plantCall, Local.step, embed, config, hs, view,
             h.1, h.2.1, h.2.2.1, h.2.2.2]
   | forward =>
       cases hs : s.forward with
       | none => simp [invoke, call, forwardCall, Mediation.step, embed, hs, view]
       | some x =>
           have h := mediationInvoke_time (Model.forward a.mode) (context a)
             [BridgeExamples.randomKey] x i tick s.used.keys answer
             (context_zero a (Model.forward a.mode).key)
           simp only [mediatorView, Prod.mk.injEq] at h
           have ha : (context a).active = true := rfl
           have he : (context a).executionPermitted = true := rfl
           simp only [invoke, call, Option.isSome_none, Bool.false_eq_true, if_false,
             forwardCall, Mediation.step, embed, config, hs, ha, he, Bool.not_true,
             view, stoppedAt, out]
           simp only [h.1, h.2.1, h.2.2]
   | backward =>
       cases hs : s.backward with
       | none => simp [invoke, call, backwardCall, Mediation.step, embed, config, hs, view]
       | some x =>
           have hz (src : Source) (visits : Nat)
               (found : resolve BridgeExamples.pass.key
                 ({context a with executionPermitted := a.returnPermitted}).sources =
                   (some src, visits)) : src.release = 0 := by
             exact context_zero a BridgeExamples.pass.key src visits found
           have h := mediationInvoke_time BridgeExamples.pass
             {context a with executionPermitted := a.returnPermitted} [] x i tick
             s.used.keys answer hz
           simp only [mediatorView, Prod.mk.injEq] at h
           have ha : (context a).active = true := rfl
           by_cases hp : a.returnPermitted = true
           · have h' := h
             simp only [ha, hp] at h'
             simp only [invoke, call, Option.isSome_none, Bool.false_eq_true, if_false,
               backwardCall, Mediation.step, embed, config, hs, ha, hp, Bool.not_true,
               view, stoppedAt, out]
             simp only [h'.1, h'.2.1, h'.2.2]
           · have hp' : a.returnPermitted = false := Bool.eq_false_of_not_eq_true hp
             simp [invoke, call, backwardCall, Mediation.step, embed, config,
               hs, view, ha, hp']
   | ack =>
       cases hs : s.controller with
       | none => simp [invoke, call, controllerCall, Local.step, embed, hs, view]
       | some x =>
           have h := admittedInvoke_time Laboratory.controllerCode (context a)
             Refinement.controllerKey x (taggedInput true i) tick s.used.keys answer
             (context_zero a Refinement.controllerKey)
           simp only [localView, Prod.mk.injEq] at h
           simp [invoke, call, controllerCall, Local.step, embed, config, hs, view,
             h.1, h.2.1, h.2.2.1, h.2.2.2]

/-- No permitted native call manufactures a third source or a repeated one-shot
account entry. The entire ordered account is retained in the finite carrier. -/
 theorem C2_T1_native_account (a : Parameters) (s : C2.Live) (ph : Protocol.Phase)
    (i : Fin 2) (tick : Nat) (p : Provider) :
    (view (invoke a s ph i tick p)).used.isSome=true := by
   cases ph with
   | encode =>
       cases hs : s.controller with
       | none => simp [invoke, call, controllerCall, Local.step, embed, hs, view,
           C2.C2_T1_used_roundtrip]
       | some x =>
           have hu := admittedInvoke_unknown_used Laboratory.controllerCode (context a)
             Refinement.controllerKey x (taggedInput false i) tick s.used.keys p 2 (by
               simp [context, resolve, Refinement.controllerKey,
                 BridgeExamples.randomKey, Refinement.plantKey])
           simp [invoke, call, controllerCall, Local.step, embed, config, hs, view, hu,
             C2.C2_T1_used_roundtrip]
   | plant =>
       cases hs : s.plant with
       | none => simp [invoke, call, plantCall, Local.step, embed, hs, view,
           C2.C2_T1_used_roundtrip]
       | some x =>
           have hu := admittedInvoke_registered_account Laboratory.plantCode a
             Refinement.plantKey (Or.inr rfl) x i tick s.used p
           simp [invoke, call, plantCall, Local.step, embed, config, hs, view, hu,
             C2.C2_T1_used_roundtrip]
   | forward =>
       cases hs : s.forward with
       | none => simp [invoke, call, forwardCall, Mediation.step, embed, hs, view,
           C2.C2_T1_used_roundtrip]
       | some x =>
           have hk : (Model.forward a.mode).key = BridgeExamples.randomKey := by
             cases a.mode <;> rfl
           have hu := mediationInvoke_random_account (Model.forward a.mode) hk a x i tick
             s.used p
           have ha : (context a).active = true := rfl
           have he : (context a).executionPermitted = true := rfl
           simp only [invoke, call, Option.isSome_none, Bool.false_eq_true, if_false,
             forwardCall, Mediation.step, embed, config, hs, ha, he, Bool.not_true,
             view]
           exact hu
   | backward =>
       cases hs : s.backward with
       | none => simp [invoke, call, backwardCall, Mediation.step, embed, config, hs, view,
           C2.C2_T1_used_roundtrip]
       | some x =>
           have hu := mediationInvoke_blocked_used BridgeExamples.pass
             {context a with executionPermitted := a.returnPermitted} [] x i tick
             s.used.keys p (by simp)
           have ha : (context a).active = true := rfl
           by_cases hp : a.returnPermitted = true
           · have hu' :
                 (Mediation.invoke BridgeExamples.pass
                   {active := true, executionPermitted := true, sources := (context a).sources}
                   [] x i tick s.used.keys p).used = s.used.keys := by
                 simpa only [ha, hp] using hu
             simp only [invoke, call, Option.isSome_none, Bool.false_eq_true, if_false,
               backwardCall, Mediation.step, embed, config, hs, ha, hp, Bool.not_true,
               view, hu']
             simpa using congrArg Option.isSome (C2.C2_T1_used_roundtrip s.used)
           · have hp' : a.returnPermitted = false := Bool.eq_false_of_not_eq_true hp
             simp [invoke, call, backwardCall, Mediation.step, embed, config, hs, view,
               ha, hp', C2.C2_T1_used_roundtrip]
   | ack =>
       cases hs : s.controller with
       | none => simp [invoke, call, controllerCall, Local.step, embed, hs, view,
           C2.C2_T1_used_roundtrip]
       | some x =>
           have hu := admittedInvoke_unknown_used Laboratory.controllerCode (context a)
             Refinement.controllerKey x (taggedInput true i) tick s.used.keys p 2 (by
               simp [context, resolve, Refinement.controllerKey,
                 BridgeExamples.randomKey, Refinement.plantKey])
           simp [invoke, call, controllerCall, Local.step, embed, config, hs, view, hu,
             C2.C2_T1_used_roundtrip]

/-- Positive calibrated native semantic equations are not assumed: they are the
existing actual-code theorem, specialized to these unchanged tables. -/
 theorem C2_T1_native_semantics (mode : Model.Mode) (ph : Protocol.Phase) (s : Model.Packet)
    (tick work completed : Nat) (used : List Key)
    (t : Fin (Weighted.total (Model.row mode ph s).cells)) :
    Refinement.projectResult s
      (call (Refinement.config mode) (Refinement.response t.val)
        (Refinement.embed s tick used work completed) ph s.message)=Model.choose mode ph s t.val :=
   Refinement.C1_T4_actual_stage mode ph s tick used work completed t

 theorem C2_T1_native_normalized (mode : Model.Mode) (ph : Protocol.Phase) (s : Model.Packet) :
    LadderCompose.rowMass (Model.kernel mode ph s)=1 := (Model.kernel mode ph).row_mass_one s

end C2.Native
