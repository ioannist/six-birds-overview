import C2.Receipt.Normalizer

/-! Appending actual records keeps incurred costs and sources. Stochastic bind
uses a continuation law conditional on the actual first outcome. Marginal
reports alone supply no such coupling. -/
namespace C2.Receipt
open C1 C1.FiniteLaw C2.Resources

structure Continuation (t : Task) (p : Packet) where
  suffix : List C2.Input
  next : Task
  sameConfig : next.config=t.config
  starts : next.initial=p.finish
  word : next.inputs=suffix
  prior : next.prior=p.journal
  native : next.nativeSources=t.nativeSources

 theorem C2_T5_recorded_append (t : Task) (p : Packet) (hp:Bound t p)
    (c : Continuation t p) (q : Packet) (hq:Bound c.next q) :
    C2.run t.config t.initial (t.inputs++c.suffix)=(q.finish,p.events++q.events) := by
   have ha: C2.run t.config t.initial t.inputs=(p.finish,p.events) :=
     (C2.C2_T1_recorded_iff _ _ _ _ _).mp hp.1.1
   have hb: C2.run c.next.config c.next.initial c.next.inputs=(q.finish,q.events) :=
     (C2.C2_T1_recorded_iff _ _ _ _ _).mp hq.1.1
   rw [c.sameConfig,c.starts,c.word] at hb
   rw [C2.C2_T1_run_append]
   simp only [ha, hb]

 theorem C2_T5_history_append (t : Task) (p : Packet) (hp:Bound t p)
    (c : Continuation t p) (q : Packet) (hq:Bound c.next q) :
    q.journal=t.prior++p.events++q.events := by
   rw [hq.1.2.1,c.prior,hp.1.2.1]

 theorem C2_T5_incurred_work (t : Task) (p : Packet) (hp:Bound t p)
    (c : Continuation t p) (q : Packet) (hq:Bound c.next q) :
    q.finish.work=t.initial.work+p.declaredWork+q.declaredWork := by
   have ha:=C2.C2_T1_actual_work t.config t.initial t.inputs
   have hb:=C2.C2_T1_actual_work c.next.config c.next.initial c.next.inputs
   rw [(C2.C2_T1_recorded_iff _ _ _ _ _).mp hp.1.1] at ha
   rw [(C2.C2_T1_recorded_iff _ _ _ _ _).mp hq.1.1,c.starts] at hb
   simp only at ha hb
   rw [hp.1.2.2.2.2,hq.1.2.2.2.2]
   omega

 theorem C2_T5_incurred_credits (t : Task) (p : Packet) (hp:Bound t p)
    (c : Continuation t p) (q : Packet) (hq:Bound c.next q) :
    stock q.finish.live+p.declaredSpent+q.declaredSpent=
      stock t.initial.live+p.declaredSupply+q.declaredSupply := by
   have a:=(C2_T5_recorded_accounts t p hp.1).1
   have b:=(C2_T5_recorded_accounts c.next q hq.1).1
   simp only [Meaning,c.starts] at a b
   omega

 theorem C2_T5_source_append (a b : List C2.Event) :
    sourceWord (a++b)=sourceWord a++sourceWord b := sourceWord_append a b

/-- The second law is indexed by the actual first outcome, not an unrelated
marginal law copied from a different initialization. -/
theorem C2_T5_conditional_append (mu : Law A) (K : A → Law B) (test : B → Rat) :
    expect (bind mu K) test=expect mu (fun a=>expect (K a) test) := expect_bind mu K test

 theorem C2_T5_conditional_mass (mu : Law A) (K : A → Law B) :
    expect (bind mu K) (fun _=>1)=1 := (bind mu K).normalized

 theorem C2_T5_packet_does_not_erase_prefix (t : Task) (p : Packet) (h:Bound t p) :
    ∃ tail,p.journal=t.prior++tail := ⟨p.events,h.1.2.1⟩

end C2.Receipt
